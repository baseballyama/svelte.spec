<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowindex=" ">x</div>
<div aria-rowindex="	
">x</div>
<div aria-rowindex="0">x</div>
<div aria-rowindex="-0">x</div>
<div aria-rowindex="+3">x</div>
<div aria-rowindex="5.">x</div>
<div aria-rowindex="2.0">x</div>
<div aria-rowindex="1e2">x</div>
<div aria-rowindex=" 0x1F ">x</div>
<div aria-rowindex="0b11">x</div>
<div aria-rowindex="0o17">x</div>
<div aria-rowindex=" 7 ">x</div>
<div aria-rowindex="﻿7">x</div>
<div aria-rowindex="&#52;2">x</div>
<div aria-rowindex="9007199254740993">x</div>
<div aria-rowindex={''}>x</div>
<div aria-rowindex="{x}">x</div>
