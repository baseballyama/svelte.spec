<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#if e}<svelte:self><p slot="{e}">a</p></svelte:self>{/if}
