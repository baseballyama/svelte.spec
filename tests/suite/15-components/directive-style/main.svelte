<script>
	import Child from './Child.svelte';
	let x = $state(0);
	function f() {}
</script>

<Child style:color="red" />
