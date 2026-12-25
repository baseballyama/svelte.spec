<script>
	const b = 'instance';
</script>

{#each ['item'] as b (console.log(b) ?? b)}
	<i>{b}</i>
{/each}
