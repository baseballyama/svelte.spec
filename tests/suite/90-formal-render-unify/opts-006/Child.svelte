<svelte:options namespace="svg" /><script>
	let { x, c } = $props();
</script>n {x}{#if c}<svelte:element this={'rect'} width={'' + x} />{/if}