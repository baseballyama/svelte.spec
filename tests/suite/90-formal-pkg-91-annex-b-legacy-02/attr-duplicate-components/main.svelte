<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<svelte:component this={Child}><Child slot="a" /><svelte:component this={Child} slot="a" /></svelte:component>
