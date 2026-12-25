<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowspan=" ">x</div>
<div aria-rowspan="	
">x</div>
<div aria-rowspan="0">x</div>
<div aria-rowspan="-0">x</div>
<div aria-rowspan="+3">x</div>
<div aria-rowspan="5.">x</div>
<div aria-rowspan="2.0">x</div>
<div aria-rowspan="1e2">x</div>
<div aria-rowspan=" 0x1F ">x</div>
<div aria-rowspan="0b11">x</div>
<div aria-rowspan="0o17">x</div>
<div aria-rowspan=" 7 ">x</div>
<div aria-rowspan="﻿7">x</div>
<div aria-rowspan="&#52;2">x</div>
<div aria-rowspan="9007199254740993">x</div>
<div aria-rowspan={''}>x</div>
<div aria-rowspan="{x}">x</div>
