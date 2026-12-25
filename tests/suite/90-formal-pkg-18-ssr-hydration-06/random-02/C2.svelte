<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('h', p_q2);
	if (run() && [0,1].includes(run().attempt)) throw new Error('x2');
	const c_z = getContext('z');
	let s_a2 = $state(p_q2);
	export { s_a2 as a2 };
</script>

<b>{'u'}</b>
<div>
	<b>{c_z}</b>
	<div>
		<p>{'v'}</p>
		<u>{p_q2}</u>
		<u>{s_a2}</u>
	</div>
</div>
