<script>
	import Child from './Child.svelte';
	let { on } = $props();
</script>{#if on}<a><g></g></a>{/if}{#if on}<a><svg></svg></a>{/if}{#if on}<a>x{#if on}<g></g>{/if}</a>{/if}{#if on}<a><foo></foo></a>{/if}<p>{#if on}<a></a>{/if}</p><p><Child><a><rect></rect></a></Child></p>