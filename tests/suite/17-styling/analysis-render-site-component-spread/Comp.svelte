<script>
	let { snip, ...rest } = $props();
</script>

{#if snip}{@render snip()}{/if}
