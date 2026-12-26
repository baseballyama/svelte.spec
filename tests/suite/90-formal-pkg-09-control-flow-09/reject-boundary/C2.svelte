<script>
	import { log, ran } from './rt.svelte.js';
	let { p, on, x } = $props();
</script>

<svelte:boundary>o<div><svelte:boundary>{#if on}a <p>{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{/await} z</p>{/if}</svelte:boundary></div>{#snippet failed(e)}{log('handled', e)}<s>outer {e}</s>{/snippet}</svelte:boundary>.
