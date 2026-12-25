<script>
	const b = 'instance';
</script>

{#await { v: 'value' } then { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/await}
