<script>
	let b = $state();
	let d = $state();
</script>

<svelte:body bind:this={b} />
<svelte:document bind:this={d} />
<output>{b === document.body} {d === document}</output>
