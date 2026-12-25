<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#snippet row(b)}
	<i>{b}</i>
	{#if true}
		{@const b = 'inner'}
		<i>{b}</i>
	{/if}
	<i>{b}</i>
{/snippet}
{@render row('argument')}
