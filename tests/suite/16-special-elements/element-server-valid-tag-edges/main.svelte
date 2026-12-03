<script>
	const tags = ['x-é', 'x-a.b_c·d', 'x-', 'x-1-2', 'DIV', 'My-Element', 'h1', 'x-😀'];
</script>

{#each tags as tag}<svelte:element this={tag}>{tag}</svelte:element>{/each}
