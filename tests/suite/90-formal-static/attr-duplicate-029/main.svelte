<script>
	import Child from './Child.svelte';
	let v = $state('');
	let rest = {};
	function f() {}
</script>

<Child bind:value={v} {...rest} bind:value={v} />
