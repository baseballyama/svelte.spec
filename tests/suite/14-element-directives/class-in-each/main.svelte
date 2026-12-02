<script>
	const things = ['one', 'two', 'three'];
	let selected = $state('two');
</script>

<button onclick={() => (selected = 'three')}>select</button>
{#each things as thing}
	<div class:selected={selected === thing}>{thing}</div>
{/each}
