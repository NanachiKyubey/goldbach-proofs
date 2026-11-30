@echo off
setlocal
cd /d "%~dp0"
where python >nul 2>nul
if not errorlevel 1 (
    python -B "%~dp0tools\start_local.py" %*
    goto finished
)
where py >nul 2>nul
if not errorlevel 1 (
    py -3 -B "%~dp0tools\start_local.py" %*
    goto finished
)
echo Python 3.10 or newer is required. Install Python and enable Add to PATH.
pause
exit /b 1
:finished
set "result=%errorlevel%"
if not "%result%"=="0" (
    echo.
    echo Local service failed. See the error and log path above.
    pause
)
exit /b %result%
