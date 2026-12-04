<svelte:options namespace="html" /><script>
	let { x, c } = $props();
</script>{#if c}<svelte:element this={'circle'} data-x={'' + x} />{/if}