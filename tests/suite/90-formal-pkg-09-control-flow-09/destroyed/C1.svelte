<script>
	import { log, ran } from './rt.svelte.js';
	let { p, on, x } = $props();
</script>

a <p>{#if on}{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{:then v}<u>{log('enter', 1)}</u><b>{v}</b>{x}{:catch e}<u>{log('enter', 2)}</u><i>{e}</i>{x}{/await}{:else}off{/if} z</p>
