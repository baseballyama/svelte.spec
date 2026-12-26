<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button onclick="{f}">a</button>
<button on:click={f}>a</button>
