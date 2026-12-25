<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#if true}
	{let b = 'inner'}
	<i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{/if}
<i>{b}</i>
