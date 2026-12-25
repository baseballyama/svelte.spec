<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<Child><p slot="a">b</p>c<p slot="b">b</p><svelte:fragment slot="&#97;">d</svelte:fragment></Child>
