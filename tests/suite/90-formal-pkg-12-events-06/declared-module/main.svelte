<script module>
	const onclick = () => {};
</script>

<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button {onclick}>a</button>
{#if e}<Child><button {onclick}>a</button></Child>{/if}
<svelte:window {onclick} />
