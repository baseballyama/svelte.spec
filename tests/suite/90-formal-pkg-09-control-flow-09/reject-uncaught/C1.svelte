<script>
	import { log, ran } from './rt.svelte.js';
	let { p, on, x } = $props();
</script>

a <p>{#if on}{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{/await}{:else}off{/if} z</p>
