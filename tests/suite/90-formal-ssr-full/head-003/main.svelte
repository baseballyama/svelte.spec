<svelte:options css="injected" />

<script>
	import C1 from './C1.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<svelte:head><meta name="gen" content="c0-0" /><meta name="gen" content="c0-1" /></svelte:head>
<p class="c0">c0</p>
<C1 />

<style>
	.c0 { color: red; }
</style>
