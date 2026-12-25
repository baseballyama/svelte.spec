<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child>{#if e}<svelte:fragment>a</svelte:fragment>{/if}</Child>
