<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<p class="c0">c0</p>
<C1 />
<C2 />
<C1 />
<svelte:head><title>t0-0</title><meta name="gen" content="c0-1" /></svelte:head>

<style>
	.c0 { color: red; }
</style>
