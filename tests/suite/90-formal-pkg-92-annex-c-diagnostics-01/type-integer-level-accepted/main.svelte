<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-level=" ">x</div>
<div aria-level="	
">x</div>
<div aria-level="0">x</div>
<div aria-level="-0">x</div>
<div aria-level="+3">x</div>
<div aria-level="5.">x</div>
<div aria-level="2.0">x</div>
<div aria-level="1e2">x</div>
<div aria-level=" 0x1F ">x</div>
<div aria-level="0b11">x</div>
<div aria-level="0o17">x</div>
<div aria-level=" 7 ">x</div>
<div aria-level="﻿7">x</div>
<div aria-level="&#52;2">x</div>
<div aria-level="9007199254740993">x</div>
<div aria-level={''}>x</div>
<div aria-level="{x}">x</div>
