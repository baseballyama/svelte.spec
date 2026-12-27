<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#each [n] as b}<p>{const a = b}{const b = 1}</p>{/each}
