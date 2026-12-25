<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('h', p_q2);
	if (run() && [0].includes(run().attempt)) throw new Error('x2');
	let s_a2 = $state('u');
	let s_b2 = $state('v');
	export { s_a2 as a2, s_b2 as b2 };
</script>

<i>{'w'}</i>
