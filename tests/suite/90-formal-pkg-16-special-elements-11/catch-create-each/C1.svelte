<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	log(f('script', { boom: ['script!'] }));
</script>

c
