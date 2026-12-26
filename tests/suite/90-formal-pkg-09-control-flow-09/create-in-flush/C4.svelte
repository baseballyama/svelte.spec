<script>
	import { log, ran } from './rt.svelte.js';
	let { p, on, x } = $props();
</script>

<svelte:boundary>a <p>{#if on}{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{:then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{/await}{:else}off{/if} z</p>{#snippet failed(e)}{log('handled', e)}<s>b {e}</s>{/snippet}</svelte:boundary>
