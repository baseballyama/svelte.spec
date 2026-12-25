<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#if true}
	{#snippet b(n)}<i>{n}{typeof b}</i>{/snippet}
	{@render b(1)}
	<i>{typeof b}</i>
{/if}
<i>{b}</i>
