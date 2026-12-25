<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each ['item'] as b (console.log(b) ?? b)}
	<i>{b}</i>
{/each}
