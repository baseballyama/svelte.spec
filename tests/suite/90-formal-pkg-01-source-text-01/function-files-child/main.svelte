<script>
	let x = 0, y;
	import Child from './Child.svelte';
	$: y = x;
</script>

<Child />
