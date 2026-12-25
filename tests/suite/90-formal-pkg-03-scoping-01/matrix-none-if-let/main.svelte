{#if true}
	{let b = 'inner'}
	<i>{typeof b}</i>
	{#if true}<i>{typeof b}</i>{/if}
{/if}
<i>{typeof b}</i>
