<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	log(f('nested', { boom: ['nested!'] }));
</script>

c
