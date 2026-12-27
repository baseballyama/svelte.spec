<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('effect', { boom: ['effect!'] })));
</script>

c
