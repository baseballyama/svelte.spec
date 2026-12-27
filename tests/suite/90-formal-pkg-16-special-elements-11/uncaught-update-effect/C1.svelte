<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('effect', { boom: [0, '1', 'effect!'] }, () => source.a)));
</script>

c
