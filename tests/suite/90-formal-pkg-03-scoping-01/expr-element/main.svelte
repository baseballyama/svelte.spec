<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<svelte:element this={b === 'inner' ? 'i' : 'b'}>t</svelte:element>{/each}
<i>{b}</i>
