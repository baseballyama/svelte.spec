<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
	import onclick from './Child.svelte';
</script>

<button {onclick}>a</button>
{#if e}<Child><button {onclick}>a</button></Child>{/if}
<svelte:window {onclick} />
