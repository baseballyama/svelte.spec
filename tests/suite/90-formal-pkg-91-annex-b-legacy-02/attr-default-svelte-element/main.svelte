<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><p slot="default">a</p><svelte:element this={'i'} slot="s" /></Child>
