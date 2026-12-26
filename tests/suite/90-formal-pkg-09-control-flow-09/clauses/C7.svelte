<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x } = $props();
</script>

<svelte:boundary>a <p>{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{:then}<u>{log('enter', 1)}</u>done{:catch}<u>{log('enter', 2)}</u>caught{/await} z</p>{#snippet failed(e)}{log('handled', e)}<s>b {e}</s>{/snippet}</svelte:boundary>
