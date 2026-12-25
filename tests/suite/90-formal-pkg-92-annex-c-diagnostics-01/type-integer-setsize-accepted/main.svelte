<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-setsize=" ">x</div>
<div aria-setsize="	
">x</div>
<div aria-setsize="0">x</div>
<div aria-setsize="-0">x</div>
<div aria-setsize="+3">x</div>
<div aria-setsize="5.">x</div>
<div aria-setsize="2.0">x</div>
<div aria-setsize="1e2">x</div>
<div aria-setsize=" 0x1F ">x</div>
<div aria-setsize="0b11">x</div>
<div aria-setsize="0o17">x</div>
<div aria-setsize=" 7 ">x</div>
<div aria-setsize="﻿7">x</div>
<div aria-setsize="&#52;2">x</div>
<div aria-setsize="9007199254740993">x</div>
<div aria-setsize={''}>x</div>
<div aria-setsize="{x}">x</div>
