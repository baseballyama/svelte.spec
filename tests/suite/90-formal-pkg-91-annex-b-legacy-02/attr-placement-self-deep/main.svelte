<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#if e}<svelte:self>{#key e}<i slot="a">b</i>{/key}</svelte:self>{/if}
