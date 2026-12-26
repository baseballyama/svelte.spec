<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x } = $props();
</script>

<svelte:boundary>a <p>{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{/await} z</p>{#snippet failed(e)}{log('handled', e)}<s>b {e}</s>{/snippet}</svelte:boundary>
