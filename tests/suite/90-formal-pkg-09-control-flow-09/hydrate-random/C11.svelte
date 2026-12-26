<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x, on, n } = $props();
</script>

<svelte:boundary><svelte:boundary><svelte:boundary>a <p>{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{:then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{/await} z</p>{#snippet failed(e)}{log('handled', e)}<s>two {e}</s>{/snippet}</svelte:boundary></svelte:boundary>{#snippet failed(e)}{log('handled', e)}<s>root {e}</s>{/snippet}</svelte:boundary>
