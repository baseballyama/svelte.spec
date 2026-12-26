<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
	function onclick() {}
</script>

<button {onclick}>a</button>
{#if e}<Child><button {onclick}>a</button></Child>{/if}
<svelte:window {onclick} />
