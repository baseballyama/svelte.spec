<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colcount=" ">x</div>
<div aria-colcount="	
">x</div>
<div aria-colcount="0">x</div>
<div aria-colcount="-0">x</div>
<div aria-colcount="+3">x</div>
<div aria-colcount="5.">x</div>
<div aria-colcount="2.0">x</div>
<div aria-colcount="1e2">x</div>
<div aria-colcount=" 0x1F ">x</div>
<div aria-colcount="0b11">x</div>
<div aria-colcount="0o17">x</div>
<div aria-colcount=" 7 ">x</div>
<div aria-colcount="﻿7">x</div>
<div aria-colcount="&#52;2">x</div>
<div aria-colcount="9007199254740993">x</div>
<div aria-colcount={''}>x</div>
<div aria-colcount="{x}">x</div>
