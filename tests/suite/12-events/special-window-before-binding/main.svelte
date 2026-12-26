<script>
	let width = $state(0);
</script>

<svelte:window bind:innerWidth={width} onresize={() => console.log(width)} />
<p>{width}</p>
