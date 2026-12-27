<script>
	import { f, log, source } from './lib.svelte.js';
	import C3 from './C3.svelte';
	let { up, ev } = $props();
	$effect.pre(() => log(f('before', {}, () => source.b)));
</script>

<C3 ev={ev} />
