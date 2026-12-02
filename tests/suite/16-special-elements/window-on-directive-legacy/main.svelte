<script>
	let foo = true;
</script>

<svelte:window on:click={() => (foo = !foo)} />
<output>{foo}</output>
