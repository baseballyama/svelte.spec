<script>
	const b = 'instance';
</script>

{#snippet row(b)}
	<i>{b}</i>
	{#if true}
		{@const b = 'inner'}
		<i>{b}</i>
	{/if}
	<i>{b}</i>
{/snippet}
{@render row('argument')}
