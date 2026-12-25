<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colindex=" ">x</div>
<div aria-colindex="	
">x</div>
<div aria-colindex="0">x</div>
<div aria-colindex="-0">x</div>
<div aria-colindex="+3">x</div>
<div aria-colindex="5.">x</div>
<div aria-colindex="2.0">x</div>
<div aria-colindex="1e2">x</div>
<div aria-colindex=" 0x1F ">x</div>
<div aria-colindex="0b11">x</div>
<div aria-colindex="0o17">x</div>
<div aria-colindex=" 7 ">x</div>
<div aria-colindex="﻿7">x</div>
<div aria-colindex="&#52;2">x</div>
<div aria-colindex="9007199254740993">x</div>
<div aria-colindex={''}>x</div>
<div aria-colindex="{x}">x</div>
