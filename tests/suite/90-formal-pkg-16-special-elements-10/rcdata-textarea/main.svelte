<script>
	let { tag, texts } = $props();
</script>

{#each texts as s}<svelte:element this={tag}>{s}</svelte:element>{/each}
