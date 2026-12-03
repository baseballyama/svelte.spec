<script>
	const P = globalThis.__ro;
</script>

<svelte:window bind:innerWidth={null, (v) => { P.sets.push(v); P.set(v); }} />
