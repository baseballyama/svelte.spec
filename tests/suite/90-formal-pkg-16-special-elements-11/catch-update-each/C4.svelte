<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect.pre(() => log(f('pre', { boom: [0, '1', 'pre!'] }, () => source.a)));
</script>

c
