<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('e', {}, () => source.a)));
</script>

<p>content</p>
