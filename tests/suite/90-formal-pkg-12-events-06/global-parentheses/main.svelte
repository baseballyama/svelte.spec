<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button onclick={(onclick)}>a</button>
<button onclick={(((onclick)))}>a</button>
<button onclick="{( onclick )}">a</button>
