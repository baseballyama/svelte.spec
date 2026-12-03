<svelte:options css="injected" />

<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<p class="c0">c0</p>
<C1 />
<C2 />
<svelte:head><meta name="gen" content="c0-0" /><meta name="gen" content="c0-1" /><meta name="gen" content="c0-2" /></svelte:head>

<style>
	.c0 { color: red; }
</style>
