<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<!-- svelte-ignore attribute_global_event_reference -->
<button {onclick}>a</button>
<!-- svelte-ignore attribute_global_event_reference -->
{#if e}<button {onclick}>a</button>{/if}
<button {onclick}>a</button>
