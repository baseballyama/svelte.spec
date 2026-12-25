<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [[null, 1]] as [a = J(b), b]}<p>{J(a)}|{b}</p>{/each}
