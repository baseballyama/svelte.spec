<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x, n } = $props();
</script>

<svelte:boundary>o<svelte:boundary>a <p>{#await ran(p) then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{/await} z</p>{#snippet failed(e)}{log('handled', e)}{n.y}{/snippet}</svelte:boundary>{#snippet failed(e)}{log('handled', e)}<s>outer {e}</s>{/snippet}</svelte:boundary>.
