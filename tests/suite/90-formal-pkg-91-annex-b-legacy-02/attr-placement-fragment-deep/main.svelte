<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><svelte:component this={Child}><svelte:element this={"p"}>a</svelte:element><div><svelte:element this={"p"} slot="a" /></div></svelte:component></Child>
