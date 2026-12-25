<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q3: p_q3 } = $props();
	setContext('k', p_q3);
	if (run() && [0].includes(run().attempt)) throw new Error('x3');
</script>

<p>{'l'}</p>
