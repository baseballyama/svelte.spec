<script>
	const f = () => ({ duration: 100 });
</script>

{#each [1] as x (x)}<p animate:f={await 1}>x</p>{/each}
