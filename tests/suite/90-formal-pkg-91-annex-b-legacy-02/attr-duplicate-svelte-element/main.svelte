<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><svelte:element this={'p'} slot="a" /><svelte:self slot="a" /></Child>
