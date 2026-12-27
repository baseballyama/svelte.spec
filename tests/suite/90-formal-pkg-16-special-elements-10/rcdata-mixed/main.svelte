<script>
	let { tag, texts } = $props();
</script>

{#each texts as s}<svelte:element this={tag}>a + {s} - {s}</svelte:element>{/each}
