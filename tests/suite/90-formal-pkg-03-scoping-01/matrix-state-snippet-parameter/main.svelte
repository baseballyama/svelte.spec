<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#snippet row(outer, b, w = b)}
	<i>{outer}</i><i>{b}</i><i>{w}</i>
	{#if true}<i>{b}</i>{/if}
{/snippet}
{@render row(b, 'argument')}
<i>{b}</i>
