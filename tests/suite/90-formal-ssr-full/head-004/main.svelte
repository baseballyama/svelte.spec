<script>
	import C1 from './C1.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<p class="c0">c0</p>
<C1 />
<C1 />
<C1 />
<svelte:head><title>t0-0</title><title>t0-1</title></svelte:head>

<style>
	.c0 { color: red; }
</style>
