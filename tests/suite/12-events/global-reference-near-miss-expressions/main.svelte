<button onclick={window.onclick}>a</button>
<button onclick={globalThis.onkeydown}>b</button>
<button onclick={onclick ?? null}>c</button>
<button onfocus={onblur}>d</button>
