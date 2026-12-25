<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ a: 1 }] as { a = a }}<p>{a}</p>{/each}
