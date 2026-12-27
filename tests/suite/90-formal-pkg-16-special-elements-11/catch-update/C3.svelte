<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	log(f('nested', { boom: [0, '1', 'nested!'] }, () => source.a));
</script>

c
