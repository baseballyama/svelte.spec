<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ a: 1, c: 2 }] as { a, b = c, c }}<p>{a}|{b}|{c}</p>{/each}
