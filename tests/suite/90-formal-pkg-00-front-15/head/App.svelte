<svelte:options css="injected" />

<script>
	import { log } from './helpers.js';
	import Page from './Page.svelte';

	let t = $state('<Hi>');
</script>

<h1>{log('body', t)}</h1><Page n={1}></Page><Page n={2}></Page><svelte:head><title>first {log('title', t)}</title><meta content={log('meta', t)} />{#if true}{@html '<link rel="x">'}{/if}</svelte:head>

<style>
	h1 { color: red }
</style>
