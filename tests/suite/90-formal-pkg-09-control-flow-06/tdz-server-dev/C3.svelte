<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{}] as { a = a }}<p>{a}</p>{/each}
