<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	setContext('k', 'c1');
	if (run() && [0].includes(run().attempt)) throw new Error('x1');
	let s_a1 = $state('u');
	let s_b1 = $state(p_q1);
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	export { s_a1 as a1, s_b1 as b1 };
</script>

<p>{'v'}</p>
<C2 q2={'u'} bind:this={r_r2} />
