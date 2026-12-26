<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<svelte:window onclick={f} />
<Child onclick={f} />
<button on:click={f}>a</button>
