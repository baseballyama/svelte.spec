{#each [typeof b] as outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{typeof b}</i>
{:else}
	<i>{typeof b}</i>
{/each}
<i>{typeof b}</i>
