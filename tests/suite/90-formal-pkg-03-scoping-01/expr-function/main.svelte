<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<i>{(() => { const y = b; return y; })()}</i>{/each}
<i>{b}</i>
