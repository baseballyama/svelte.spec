<script>
	let tag = $state('div');
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (tag = tag === 'div' ? 'span' : 'div')}>tag</button>
<svelte:element this={tag} class="x" class:on class:x={!on} />
<svelte:element this={tag} class:on title="t" />
