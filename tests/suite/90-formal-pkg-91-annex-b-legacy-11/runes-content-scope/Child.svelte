<svelte:options runes={true} />

<script>
	let a = $state('child');
	let n = $state(100);
</script>

<p>{a}{n}<slot /></p><button onclick={() => { n += 100; a = 'changed' }}>x</button>{#each ['item'] as a}<slot name="x" />{/each}
