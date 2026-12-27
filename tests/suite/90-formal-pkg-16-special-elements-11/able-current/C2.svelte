<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('e1', { boom: [0, '1', 'e1!'] }, () => source.a)));
</script>

content
