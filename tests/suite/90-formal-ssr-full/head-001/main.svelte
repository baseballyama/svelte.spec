<script>
	import C3 from './C3.svelte';
	import { hydrate, unmount, flushSync } from 'svelte';
	export const api = { hydrate, unmount, flushSync };
</script>

<svelte:head><meta name="gen" content="c0-0" /></svelte:head>
<p class="c0">c0</p>
<C3 />
<C3 />

<style>
	.c0 { color: red; }
</style>
