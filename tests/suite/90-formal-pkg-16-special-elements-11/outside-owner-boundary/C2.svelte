<script>
	import { f, log } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('checked-e', {}, up[0])));
</script>

c
