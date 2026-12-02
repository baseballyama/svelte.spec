<script>
	let items = ['a', 'b'];
	let clicked = [];
</script>

{#each items as item (item)}
	<button on:click={() => (clicked = [...clicked, item])}>{item}</button>
{/each}
<button on:click={() => (items = ['c', ...items])}>add</button>
<p>{clicked.join(',')}</p>
