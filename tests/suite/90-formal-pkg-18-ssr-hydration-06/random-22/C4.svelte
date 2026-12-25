<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q4: p_q4 } = $props();
	setContext('k', p_q4);
	if (run() && [1].includes(run().attempt)) throw new Error('x4');
	setContext('h', getContext('k'));
</script>

<p>{'l'}</p>
