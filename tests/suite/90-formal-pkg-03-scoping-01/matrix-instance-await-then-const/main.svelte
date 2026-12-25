<script>
	const b = 'instance';
</script>

{#await b then outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{b}</i>
{/await}
<i>{b}</i>
