<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<svelte:boundary {onerror}><p>a</p></svelte:boundary>
<button on:click={f}>a</button>
