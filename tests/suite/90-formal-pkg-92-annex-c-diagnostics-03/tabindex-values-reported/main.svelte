<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div tabindex>x</div>
<div tabindex="">x</div>
<div tabindex={x}>x</div>
<div tabindex="{x}">x</div>
<div tabindex="-{x}">x</div>
<div tabindex={-1}>x</div>
<div tabindex="0">x</div>
<div tabindex="1">x</div>
<div tabindex="-0">x</div>
<div tabindex="0.5">x</div>
<div tabindex=" 2 ">x</div>
<div tabindex="0x10">x</div>
<div tabindex="1e-9">x</div>
<div tabindex="Infinity">x</div>
<div tabindex=" ">x</div>
<div tabindex="-1e-999">x</div>
<div tabindex="&#48;">x</div>
