<script>
	const b = 'instance';
</script>

{#each [b] as outer, b}
	<i>{outer}</i><i>{b}</i>
{/each}
<i>{b}</i>
