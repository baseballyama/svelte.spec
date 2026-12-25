<script>
	const d = $derived(1);
</script>

{#each [{}] as { x = () => d++ }}{x()}{/each}
