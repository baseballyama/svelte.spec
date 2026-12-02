<script>
	let items = $state([{ c: 'red' }, { c: 'blue' }]);
	let width = $state('1px');
</script>

<button onclick={() => { items[1].c = 'green'; width = '2px'; }}>change</button>
{#each items as item}
	<p style:color={item.c} style:width></p>
{/each}
