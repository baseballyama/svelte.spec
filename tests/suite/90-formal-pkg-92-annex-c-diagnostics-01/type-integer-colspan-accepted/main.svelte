<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colspan=" ">x</div>
<div aria-colspan="	
">x</div>
<div aria-colspan="0">x</div>
<div aria-colspan="-0">x</div>
<div aria-colspan="+3">x</div>
<div aria-colspan="5.">x</div>
<div aria-colspan="2.0">x</div>
<div aria-colspan="1e2">x</div>
<div aria-colspan=" 0x1F ">x</div>
<div aria-colspan="0b11">x</div>
<div aria-colspan="0o17">x</div>
<div aria-colspan=" 7 ">x</div>
<div aria-colspan="﻿7">x</div>
<div aria-colspan="&#52;2">x</div>
<div aria-colspan="9007199254740993">x</div>
<div aria-colspan={''}>x</div>
<div aria-colspan="{x}">x</div>
