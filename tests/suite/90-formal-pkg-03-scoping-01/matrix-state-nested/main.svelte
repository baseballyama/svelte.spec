<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each ['item'] as b}
	<i>{b}</i>
	{#snippet row(b)}
		<i>{b}</i>
		{#await 'value' then b}
			<i>{b}</i>
			<i>{['param'].map((b) => b)[0]}</i>
		{/await}
	{/snippet}
	{@render row('argument')}
	<i>{b}</i>
{/each}
<i>{b}</i>
