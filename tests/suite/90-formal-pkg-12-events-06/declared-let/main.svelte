<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<Child let:onclick><button {onclick}>a</button></Child>
<Child><button slot="s" let:onclick {onclick}>a</button></Child>
<Child><button slot="s" let:h={onclick} {onclick}>a</button></Child>
