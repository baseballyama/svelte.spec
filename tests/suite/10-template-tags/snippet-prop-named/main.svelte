<script>
	import Table from './Table.svelte';
	let rows = $state([1, 2]);
</script>

<Table {rows}>
	{#snippet header()}<th>n</th>{/snippet}
	{#snippet row(r)}<td>{r}</td>{/snippet}
</Table>
<p>{typeof row}</p>
