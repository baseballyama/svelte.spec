<script>
	import Child from './Child.svelte';
	let x = 'unrelated';
	let y;
</script>

<p>{x} {y}</p>
<Child bind:x={y} />
<p>{x} {y}</p>
