<script>
	const o = {};
</script>

{#each [{ a: 1 }] as { a: o.x }}<p>{o.x}</p>{/each}
