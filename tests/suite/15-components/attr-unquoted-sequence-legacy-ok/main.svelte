<script>
	import Child from './Child.svelte';
	let x = 1;
</script>

<Child a=x{x} b={x}y />
