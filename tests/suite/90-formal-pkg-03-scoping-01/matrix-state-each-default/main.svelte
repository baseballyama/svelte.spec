<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each [{ v: 'item' }] as { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/each}
