<script module>
	const b = 'module';
</script>

{#each ['item'] as b (console.log(b) ?? b)}
	<i>{b}</i>
{/each}
