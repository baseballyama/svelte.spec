<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	log(f('script', { boom: [0, '1', 'script!'] }, () => source.a));
</script>

c
