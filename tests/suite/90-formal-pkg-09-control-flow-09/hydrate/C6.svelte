<script>
	import { log, ran } from './rt.svelte.js';
	let { p, x } = $props();
</script>

a <p>{#await ran(p)}<u>{log('enter', 0)}</u>wait {x}{:catch e}<u>{log('enter', 2)}</u><i>{e}</i>{x}{/await} z</p>
