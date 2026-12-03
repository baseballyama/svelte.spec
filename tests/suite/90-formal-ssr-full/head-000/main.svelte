<svelte:options css="injected" />

<script>
	import C2 from './C2.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<svelte:head><title>t0-0</title><meta name="gen" content="c0-1" /></svelte:head>
<p class="c0">c0</p>
<C2 />
<C2 />
<C2 />

<style>
	.c0 { color: red; }
</style>
