<script>
	const pojo = { el: null };
	let show = $state(true);
</script>

<div bind:this={pojo.el}></div>
<output>{show}</output>
