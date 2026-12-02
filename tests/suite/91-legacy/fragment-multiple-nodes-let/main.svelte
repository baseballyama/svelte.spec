<script>
	import List from './List.svelte';
	let items = ['a', 'b'];
</script>

<List {items}>
	<svelte:fragment slot="row" let:item let:index>
		<dt>{index}</dt>
		<dd>{item}</dd>
	</svelte:fragment>
</List>
<button on:click={() => (items = [...items, 'c'])}>x</button>
