<script>
	const P = globalThis.__ro;
</script>

<svelte:document bind:fullscreenElement={null, (v) => { P.sets.push(v); P.set(v); }} />
