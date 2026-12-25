<script>
	const b = 'instance';
</script>

{#await [b, 'value'] then [outer, b]}
	<i>{outer}</i><i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{/await}
<i>{b}</i>
