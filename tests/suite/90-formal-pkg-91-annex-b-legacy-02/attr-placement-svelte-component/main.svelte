<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<x-y><svelte:component this={Child}><div><p slot="a">b</p></div></svelte:component></x-y>
