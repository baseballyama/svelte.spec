{#each ['item'] as b}
	<i>{typeof b}</i>
	{#snippet row(b)}
		<i>{typeof b}</i>
		{#await 'value' then b}
			<i>{typeof b}</i>
			<i>{['param'].map((b) => typeof b)[0]}</i>
		{/await}
	{/snippet}
	{@render row('argument')}
	<i>{typeof b}</i>
{/each}
<i>{typeof b}</i>
