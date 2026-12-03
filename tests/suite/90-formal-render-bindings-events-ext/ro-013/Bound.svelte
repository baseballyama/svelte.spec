<script>
	const P = globalThis.__ro;
</script>

<svelte:window bind:online={null, (v) => { P.sets.push(v); P.set(v); }} />
