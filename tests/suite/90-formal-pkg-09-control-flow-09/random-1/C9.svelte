<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x, on, n } = $props();
</script>

<svelte:boundary><svelte:boundary>{#if on}a <p>{#await ran(p) then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{:catch e}<u>{log('enter', 2)}</u><i>{e}</i>{x}{/await} z</p>{/if}</svelte:boundary>{#snippet failed(e)}{log('handled', e)}<s>root {e}</s>{/snippet}</svelte:boundary>
