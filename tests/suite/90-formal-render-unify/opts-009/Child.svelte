<svelte:options namespace="http://www.w3.org/2000/svg" /><script>
	let { x, c } = $props();
</script>n {x}{#if c}<svelte:element this={'rect'} width={'' + x} />{/if}