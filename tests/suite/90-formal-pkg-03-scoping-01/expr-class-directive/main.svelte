<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}<p class:on={b === 'inner'}></p>{/each}
<i>{b}</i>
