<script>
	import Child from './Child.svelte';
	let x = 0;
</script>

<Child class:active={x} />
