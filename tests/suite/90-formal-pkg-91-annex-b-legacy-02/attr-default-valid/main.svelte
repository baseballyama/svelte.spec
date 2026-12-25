<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child>
	<p slot="default">a</p>
	<i slot="s">b</i>
	<svelte:fragment slot="t">c</svelte:fragment>
	&#12;&#32;&#9;
</Child>
<Child><svelte:fragment slot="default">b</svelte:fragment></Child>
<Child><p slot="Default">b</p>c</Child>
