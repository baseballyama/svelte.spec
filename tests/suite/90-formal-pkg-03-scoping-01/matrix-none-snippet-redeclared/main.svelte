{#snippet row(b)}
	<i>{typeof b}</i>
	{#if true}
		{@const b = 'inner'}
		<i>{typeof b}</i>
	{/if}
	<i>{typeof b}</i>
{/snippet}
{@render row('argument')}
