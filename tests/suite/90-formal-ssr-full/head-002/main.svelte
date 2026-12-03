<svelte:options css="injected" />

<script>
	import C3 from './C3.svelte';
	import C2 from './C2.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<p class="c0">c0</p>
<C3 />
<C2 />
<svelte:head><title>t0-0</title><meta name="gen" content="c0-1" /><title>t0-2</title></svelte:head>

<style>
	.c0 { color: red; }
</style>
