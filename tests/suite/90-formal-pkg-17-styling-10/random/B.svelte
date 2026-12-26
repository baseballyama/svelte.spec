<svelte:options css="injected" />

<script>
	let { children } = $props();
</script>

{#if children}<div>{@render children()}</div>{/if}<p>t</p>

<style>
	@keyframes k { from { opacity: 0; } }
	p { order: 1; animation-name: k; }
	div p { z-index: 1; }
</style>
