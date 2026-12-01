<script>
	let tag = $state('div');
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<svelte:element this={tag} class="x" class:on class:x={!on} />
