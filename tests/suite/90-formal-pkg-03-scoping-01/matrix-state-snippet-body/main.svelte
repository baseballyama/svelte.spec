<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#snippet row()}
	{@const b = 'inner'}
	<i>{b}</i>
{/snippet}
{@render row()}
<i>{b}</i>
