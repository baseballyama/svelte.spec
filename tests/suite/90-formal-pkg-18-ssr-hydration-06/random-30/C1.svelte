<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q1: p_q1 } = $props();
	if (run() && [0].includes(run().attempt)) throw new Error('x1');
	let s_a1 = $state('l');
	let s_b1 = $state('l');
	export { s_a1 as a1, s_b1 as b1 };
</script>

<i>{s_a1}</i>
