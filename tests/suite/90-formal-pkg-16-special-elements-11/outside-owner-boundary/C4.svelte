<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('runs-e', {}, () => source.a, up[0])));
</script>

c
