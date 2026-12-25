<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<i>{@html b}</i>{/each}
<i>{b}</i>
