<script>
	const o = { a: 'x', b: 'y' };
</script>

<svelte:boundary><p bind:this={o.a}></p></svelte:boundary>
