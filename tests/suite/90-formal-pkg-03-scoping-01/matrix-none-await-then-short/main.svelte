{#await [typeof b, 'value'] then [outer, b]}
	<i>{outer}</i><i>{typeof b}</i>
	{#if true}<i>{typeof b}</i>{/if}
{/await}
<i>{typeof b}</i>
