<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await [b, 'value'] then [outer, b]}
	<i>{outer}</i><i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{/await}
<i>{b}</i>
