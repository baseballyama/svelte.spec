<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<Child let:onclick><button slot="s" {onclick}>a</button></Child>
<Child let:onclick>{onclick}</Child>
<button {onclick}>a</button>
