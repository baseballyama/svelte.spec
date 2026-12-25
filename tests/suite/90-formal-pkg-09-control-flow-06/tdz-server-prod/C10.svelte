<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ b: 2 }] as { a = r, ...r }}<p>{J(r)}|{J(a)}</p>{/each}
