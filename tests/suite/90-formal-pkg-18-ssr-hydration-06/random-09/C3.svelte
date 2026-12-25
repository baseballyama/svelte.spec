<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q3: p_q3 } = $props();
	setContext('k', p_q3);
	if (run() && [1].includes(run().attempt)) throw new Error('x3');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
</script>

<b>{c_h}</b>
