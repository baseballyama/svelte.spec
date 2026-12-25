<script>
	const b = 'instance';
</script>

{#each [{ v: 'item' }] as { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/each}
