<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<svelte:component this={Child} />
<Child><p slot="s"><svelte:component this={Child} /></p></Child>
<!-- svelte-ignore svelte_component_deprecated -->
<svelte:component this={Child} />
