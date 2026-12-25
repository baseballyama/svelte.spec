{#snippet row(outer, b, w = typeof b)}
	<i>{outer}</i><i>{typeof b}</i><i>{w}</i>
	{#if true}<i>{typeof b}</i>{/if}
{/snippet}
{@render row(typeof b, 'argument')}
<i>{typeof b}</i>
