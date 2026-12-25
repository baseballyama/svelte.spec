<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<svelte:component this={Child} />
<svelte:component this="{Child}" />
<svelte:component this={e && Child} />
