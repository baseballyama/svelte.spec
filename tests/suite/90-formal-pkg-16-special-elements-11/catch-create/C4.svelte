<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect.pre(() => log(f('pre', { boom: ['pre!'] })));
</script>

c
