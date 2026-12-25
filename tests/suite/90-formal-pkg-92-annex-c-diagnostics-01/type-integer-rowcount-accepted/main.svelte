<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowcount=" ">x</div>
<div aria-rowcount="	
">x</div>
<div aria-rowcount="0">x</div>
<div aria-rowcount="-0">x</div>
<div aria-rowcount="+3">x</div>
<div aria-rowcount="5.">x</div>
<div aria-rowcount="2.0">x</div>
<div aria-rowcount="1e2">x</div>
<div aria-rowcount=" 0x1F ">x</div>
<div aria-rowcount="0b11">x</div>
<div aria-rowcount="0o17">x</div>
<div aria-rowcount=" 7 ">x</div>
<div aria-rowcount="﻿7">x</div>
<div aria-rowcount="&#52;2">x</div>
<div aria-rowcount="9007199254740993">x</div>
<div aria-rowcount={''}>x</div>
<div aria-rowcount="{x}">x</div>
