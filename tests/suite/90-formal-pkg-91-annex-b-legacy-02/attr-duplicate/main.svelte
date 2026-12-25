<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><p slot="a">b</p><i slot="a">c</i></Child>
