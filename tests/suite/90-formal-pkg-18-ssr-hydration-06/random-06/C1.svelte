<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q1: p_q1 } = $props();
	if (run() && [1].includes(run().attempt)) throw new Error('x1');
	setContext('h', getContext('k'));
</script>

<b>{'l'}</b>
