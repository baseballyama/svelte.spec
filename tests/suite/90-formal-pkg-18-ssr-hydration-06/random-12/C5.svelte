<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q5: p_q5 } = $props();
	setContext('k', p_q5);
	if (run() && [1].includes(run().attempt)) throw new Error('x5');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	let s_a5 = $state(p_q5);
	let s_b5 = $state(c_h);
	export { s_a5 as a5, s_b5 as b5 };
</script>

<p>{s_a5}</p>
