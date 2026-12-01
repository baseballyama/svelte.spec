<script>
	let color = $state('red');
	let w = $state(10);
	let tag = $state('div');
</script>

<div style:color={color}></div>
<div style:color="red"></div>
<div style:color=red></div>
<div style:width="{w}px"></div>
<div style:color></div>
<div style:color = {color}></div>
<div style:color|important="red"></div>
<div style:--my-var={w}></div>
<div style:color=""></div>
<div style="color: blue" style:color></div>
<svelte:element this={tag} style:color />
