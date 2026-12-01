<script>
	let x = () => {};
</script>

<svelte:window onclick={x} />
<svelte:body onkeydown={x} />
<svelte:document onkeyup={x} />
<button on:click={x}>a</button>
