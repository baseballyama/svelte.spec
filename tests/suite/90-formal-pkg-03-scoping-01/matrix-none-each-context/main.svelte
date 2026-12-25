{#each [[typeof b, 'item']] as [outer, b]}
	<i>{outer}</i><i>{typeof b}</i>
	{#if true}<i>{typeof b}</i>{/if}
{:else}
	<i>{typeof b}</i>
{/each}
<i>{typeof b}</i>
