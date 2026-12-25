<script module>
	const b = 'module';
</script>

{#each [{ v: 'item' }] as { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/each}
