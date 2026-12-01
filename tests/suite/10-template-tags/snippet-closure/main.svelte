<script>
	let prefix = $state('#');
	let items = $state([1, 2]);
</script>

<button onclick={() => { prefix = '*'; items[0] = 10; }}>change</button>
{#each items as item}
	{@const double = item * 2}
	{#snippet show()}<p>{prefix}{item}:{double}</p>{/snippet}
	{@render show()}
{/each}
