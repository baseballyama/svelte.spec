<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('r-e', {}, up[0])));
</script>

c
