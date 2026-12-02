<script>
	let items = $state([{ id: 1, name: 'a' }, { id: 2, name: 'b' }]);
	function make(name) {
		return () => console.log('clicked', name);
	}
</script>

{#each items as item (item.id)}
	<button onclick={make(item.name)}>{item.name}</button>
{/each}
<button class="rename" onclick={() => { items[0].name = 'c'; items.reverse(); }}>rename</button>
