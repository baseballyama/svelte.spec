<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-posinset=" ">x</div>
<div aria-posinset="	
">x</div>
<div aria-posinset="0">x</div>
<div aria-posinset="-0">x</div>
<div aria-posinset="+3">x</div>
<div aria-posinset="5.">x</div>
<div aria-posinset="2.0">x</div>
<div aria-posinset="1e2">x</div>
<div aria-posinset=" 0x1F ">x</div>
<div aria-posinset="0b11">x</div>
<div aria-posinset="0o17">x</div>
<div aria-posinset=" 7 ">x</div>
<div aria-posinset="﻿7">x</div>
<div aria-posinset="&#52;2">x</div>
<div aria-posinset="9007199254740993">x</div>
<div aria-posinset={''}>x</div>
<div aria-posinset="{x}">x</div>
