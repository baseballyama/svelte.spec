<script module>
	const b = 'module';
</script>

{#await b then outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{b}</i>
{/await}
<i>{b}</i>
