<script>
	const b = 'instance';
</script>

{#await Promise.resolve('value')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{/await}
<i>{b}</i>
