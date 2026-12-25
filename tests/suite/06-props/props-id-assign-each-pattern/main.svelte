<script>
	let id = $props.id();
</script>

{#each [{}] as { a = (id = 1) }}<p>{a}{id}</p>{/each}
