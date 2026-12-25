<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#if e}<svelte:self><svelte:fragment>a</svelte:fragment></svelte:self>{/if}
