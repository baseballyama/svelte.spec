<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><p slot="a">b</p><p slot="A">b</p><p slot="b">b</p><slot slot="a" /><Child slot="c"><p slot="a">b</p></Child></Child>
<Child><p slot="a">b</p></Child>
