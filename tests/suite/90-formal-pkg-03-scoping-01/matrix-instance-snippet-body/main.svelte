<script>
	const b = 'instance';
</script>

{#snippet row()}
	{@const b = 'inner'}
	<i>{b}</i>
{/snippet}
{@render row()}
<i>{b}</i>
