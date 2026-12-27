<script>
	import Child from './Child.svelte';
	let { v, t, xs } = $props();
</script><svelte:options namespace="http://www.w3.org/2000/svg" />{#if v}t{v}{/if}<svelte:element this={t} d="x" viewBox={v}>x<svelte:element this="g">{v}</svelte:element></svelte:element>{#each xs as x}<svelte:element this={x} />{/each}<Child v={v} />