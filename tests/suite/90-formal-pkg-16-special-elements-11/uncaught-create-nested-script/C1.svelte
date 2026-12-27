<script>
	import { f, log, source } from './lib.svelte.js';
	import C2 from './C2.svelte';
	let { up, ev } = $props();
	$effect.pre(() => log(f('before', {}, () => source.b)));
</script>

<C2 ev={ev} />
