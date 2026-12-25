<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button title="t" tabindex="+3">x</button>
<button title="t" tabindex=".5">x</button>
<button title="t" tabindex="5.">x</button>
<button title="t" tabindex="2.0">x</button>
<button title="t" tabindex="1.5">x</button>
<button title="t" tabindex="1e2">x</button>
<button title="t" tabindex="1e-2">x</button>
<button title="t" tabindex="1e400">x</button>
<button title="t" tabindex="Infinity">x</button>
<button title="t" tabindex=" 0x1F ">x</button>
<button title="t" tabindex="0b11">x</button>
<button title="t" tabindex="0o17">x</button>
<button title="t" tabindex=" 7 ">x</button>
<button title="t" tabindex="﻿7">x</button>
<button title="t" tabindex="&#52;2">x</button>
<button title="t" tabindex="9007199254740993">x</button>
<button title="t" tabindex>x</button>
<button title="t" tabindex=1>x</button>
<button title="t" TabIndex="1">x</button>
<button title="t" TABINDEX>x</button>
