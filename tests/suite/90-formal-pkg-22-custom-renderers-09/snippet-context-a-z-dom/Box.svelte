<svelte:options customRenderer="./z.js" />
<script>
	import { getContext, setContext } from 'svelte';
	import { cat } from './record.js';
	let { on, children } = $props();
	const m = getContext('m');
	const r = getContext('r');
	setContext('box', cat('B', r));
	setContext('m', cat('box:', m));
</script>
<box>{@render children(on)}<ctx>{cat(m, cat('/', cat(r, '/')))}</ctx></box>
