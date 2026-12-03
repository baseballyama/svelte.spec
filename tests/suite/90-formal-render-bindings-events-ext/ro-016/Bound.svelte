<script>
	const P = globalThis.__ro;
</script>

<svelte:document bind:pointerLockElement={null, (v) => { P.sets.push(v); P.set(v); }} />
