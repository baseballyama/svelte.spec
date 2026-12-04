<script>
	let { x, c } = $props();
</script>{#if c}<svelte:element this={'mi'} data-x={'' + x} />{:else}<mi>{x}</mi>{/if}