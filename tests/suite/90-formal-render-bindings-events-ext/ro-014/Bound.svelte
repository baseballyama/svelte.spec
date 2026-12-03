<script>
	const P = globalThis.__ro;
</script>

<svelte:document bind:visibilityState={null, (v) => { P.sets.push(v); P.set(v); }} />
