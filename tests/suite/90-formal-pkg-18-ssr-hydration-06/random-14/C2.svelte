<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('h', p_q2);
	if (run() && [0,1].includes(run().attempt)) throw new Error('x2');
	setContext('h', getContext('k'));
	const c_z = getContext('z');
	let s_a2 = $state(p_q2);
	let s_b2 = $state('w');
	export { s_a2 as a2, s_b2 as b2 };
</script>

<i>{s_b2}</i>
<div>
	<i>{s_a2}</i>
</div>
<div>
	<p>{p_q2}</p>
	<u>{c_z}</u>
</div>
