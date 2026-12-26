<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button on:click={f}>a</button>
{#if e}<Child><button onclick={f}>a</button></Child>{/if}
