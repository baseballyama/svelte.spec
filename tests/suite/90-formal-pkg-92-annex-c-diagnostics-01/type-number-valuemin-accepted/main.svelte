<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-valuemin=" ">x</div>
<div aria-valuemin="	
">x</div>
<div aria-valuemin="0">x</div>
<div aria-valuemin="-0">x</div>
<div aria-valuemin="+3">x</div>
<div aria-valuemin=".5">x</div>
<div aria-valuemin="5.">x</div>
<div aria-valuemin="2.0">x</div>
<div aria-valuemin="1.5">x</div>
<div aria-valuemin="1e2">x</div>
<div aria-valuemin="1e-2">x</div>
<div aria-valuemin="1e400">x</div>
<div aria-valuemin="-Infinity">x</div>
<div aria-valuemin="Infinity">x</div>
<div aria-valuemin=" 0x1F ">x</div>
<div aria-valuemin="0b11">x</div>
<div aria-valuemin="0o17">x</div>
<div aria-valuemin=" 7 ">x</div>
<div aria-valuemin="﻿7">x</div>
<div aria-valuemin="&#52;2">x</div>
<div aria-valuemin="9007199254740993">x</div>
<div aria-valuemin={''}>x</div>
<div aria-valuemin="{x}">x</div>
