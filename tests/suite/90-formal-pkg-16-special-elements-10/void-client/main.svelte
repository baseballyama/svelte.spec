<script>
	let { tags, s } = $props();
</script>

{#each tags as tag}<svelte:element this={tag} title={s}>content {s}<i>x</i></svelte:element>{/each}
