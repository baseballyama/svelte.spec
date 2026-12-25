<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	if (run() && [1].includes(run().attempt)) throw new Error('x1');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	let s_a1 = $state(c_h);
	export { s_a1 as a1 };
</script>

<b>{s_a1}</b>
<C2 q2={p_q1} />
