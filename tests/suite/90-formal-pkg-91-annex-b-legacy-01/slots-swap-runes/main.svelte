<script>
	import Child from './Child.svelte';
</script>

<Child let:x={y} let:y={x}>{x}-{y}</Child>
