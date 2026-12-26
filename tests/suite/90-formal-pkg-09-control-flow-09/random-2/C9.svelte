<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x, on, n } = $props();
</script>

<svelte:boundary><div>a <p>{#await ran(p) then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{:catch e}<u>{log('enter', 2)}</u><i>{e}</i>{x}{/await} z</p></div>.{#snippet failed(e)}{log('handled', e)}<s>one {e}</s>{/snippet}</svelte:boundary>
