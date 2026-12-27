<svelte:options css="injected" />

<script>
	import { log } from './helpers.js';

	let { n } = $props();
</script>

<p>{n}</p><svelte:head><title>page &amp; {log('page', n)}</title><meta name="p{n}" /></svelte:head>

<style>
	p { top: 0 }
</style>
