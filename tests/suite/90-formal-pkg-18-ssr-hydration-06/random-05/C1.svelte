<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q1: p_q1 } = $props();
	setContext('h', p_q1);
	if (run() && [0].includes(run().attempt)) throw new Error('x1');
	let s_a1 = $state(p_q1);
	export { s_a1 as a1 };
</script>

<b>{s_a1}</b>
