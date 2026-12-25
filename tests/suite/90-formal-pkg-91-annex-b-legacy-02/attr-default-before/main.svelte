<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<svelte:component this={Child}>b<svelte:fragment slot="default">a</svelte:fragment></svelte:component>
