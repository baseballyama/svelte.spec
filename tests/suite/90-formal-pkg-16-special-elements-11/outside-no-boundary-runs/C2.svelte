<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('r-e', {}, () => source.b, up[0])));
</script>

c
