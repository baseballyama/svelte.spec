<script>
	const P = globalThis.__ro;
</script>

<svelte:document bind:activeElement={null, (v) => { P.sets.push(v); P.set(v); }} />
