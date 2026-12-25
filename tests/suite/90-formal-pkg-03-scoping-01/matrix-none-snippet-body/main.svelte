{#snippet row()}
	{@const b = 'inner'}
	<i>{typeof b}</i>
{/snippet}
{@render row()}
<i>{typeof b}</i>
