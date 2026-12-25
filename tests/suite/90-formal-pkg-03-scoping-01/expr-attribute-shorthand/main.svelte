<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<p {...{ title: b }}></p>{/each}
<i>{b}</i>
