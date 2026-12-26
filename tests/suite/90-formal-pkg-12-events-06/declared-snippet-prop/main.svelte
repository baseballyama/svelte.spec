<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<Child>{#snippet onclick()}a{/snippet}<button {onclick}>a</button></Child>
<button {onclick}>a</button>
