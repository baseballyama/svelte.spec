<script>
	import Child from './Child.svelte';
	let { on, tag } = $props();
</script><svg><g>{#if on}<a><rect></rect></a><title>t</title>{/if}</g><Child>{#key on}<a></a>{/key}</Child><a><g>{#if on}<title>u</title>{/if}</g>{#if on}<a></a>{/if}</a><svelte:boundary>{#if on}<a></a>{/if}</svelte:boundary><svelte:element this={tag}>{#if on}<title>w</title><a></a>{/if}</svelte:element></svg><div>{#if on}<a></a><title>v</title>{/if}<svg><foreignObject><p>{#if on}<a></a>{/if}</p></foreignObject></svg></div>