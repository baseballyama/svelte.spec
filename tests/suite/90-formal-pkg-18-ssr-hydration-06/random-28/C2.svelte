<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('k', 'c2');
	if (run() && [0,1].includes(run().attempt)) throw new Error('x2');
	const c_h = getContext('h');
	let s_a2 = $state('l');
	let s_b2 = $state('l');
	export { s_a2 as a2, s_b2 as b2 };
</script>

<p>{c_h}</p>
