<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<p style:--v={b}></p>{/each}
<i>{b}</i>
