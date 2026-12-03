<script>
	import Child from './Child.svelte';
	let v = $state('');
	let rest = {};
	function f() {}
</script>

<Child on:value={f} {...rest} on:value={f} />
