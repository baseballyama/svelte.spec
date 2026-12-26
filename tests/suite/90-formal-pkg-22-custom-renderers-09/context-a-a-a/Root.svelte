<svelte:options customRenderer="./a.js" />
<script>
	import { getContext, setContext } from 'svelte';
	import { cat, log } from './record.js';
	import Later from './Later.svelte';
	import One from './One.svelte';
	let { on } = $props();
	const m = getContext('m');
	const n = getContext('n');
	log(cat('root ', cat(m, n)));
	setContext('n', cat('root:', n));
	const again = getContext('n');
	log(again);
	setContext('r', 'R');
</script>
<ctx>{cat(m, cat('/', cat(n, '/')))}</ctx><One />{#if on}<Later />{/if}
