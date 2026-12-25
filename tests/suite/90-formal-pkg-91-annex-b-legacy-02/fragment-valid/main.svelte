<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><svelte:fragment slot="s" a="b" {e} let:x>{x}</svelte:fragment><svelte:fragment>a</svelte:fragment></Child>
<svelte:component this={Child}><svelte:fragment let:x>{x}</svelte:fragment></svelte:component>
