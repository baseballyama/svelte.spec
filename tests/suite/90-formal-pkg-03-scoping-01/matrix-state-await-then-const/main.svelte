<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await b then outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{b}</i>
{/await}
<i>{b}</i>
