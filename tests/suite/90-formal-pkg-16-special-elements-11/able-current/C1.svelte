<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('e0', { boom: [0, '1', 'e0!'] }, () => source.a)));
</script>

content
