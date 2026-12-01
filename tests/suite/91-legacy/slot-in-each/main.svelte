<script>
	import List from './List.svelte';
	let items = ['a', 'b'];
</script>

<List {items} let:item let:index={i}>{i}:{item}</List>
<button on:click={() => (items = [...items, 'c'])}>add</button>
