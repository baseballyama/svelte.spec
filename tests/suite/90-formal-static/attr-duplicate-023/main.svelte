<script>
	import Child from './Child.svelte';
	let v = $state('');
	let rest = {};
	function f() {}
</script>

<Child value="1" {...rest} bind:value={v} />
