<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x, on, n } = $props();
</script>

<svelte:boundary><div><div>a <p>{#await ran(p) then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{/await} z</p></div>.</div>.{#snippet failed(e)}{log('handled', e)}<s>root {e}</s>{/snippet}</svelte:boundary>
