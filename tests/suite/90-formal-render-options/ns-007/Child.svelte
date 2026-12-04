<script>
	let { x, c } = $props();
</script>{#if c}<svelte:element this={'circle'} data-x={'' + x} />{:else}<rect width={'' + x}></rect>{/if}