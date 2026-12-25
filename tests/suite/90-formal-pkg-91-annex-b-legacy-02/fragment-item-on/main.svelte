<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><svelte:fragment on:click={f}>a</svelte:fragment></Child>
