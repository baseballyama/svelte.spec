<script module>
	const b = 'module';
</script>

{#await Promise.resolve('value')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{/await}
<i>{b}</i>
