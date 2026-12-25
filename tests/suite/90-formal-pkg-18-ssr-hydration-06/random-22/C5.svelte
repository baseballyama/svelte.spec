<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q5: p_q5 } = $props();
	setContext('h', p_q5);
	if (run() && [1].includes(run().attempt)) throw new Error('x5');
	let s_a5 = $state('v');
	export { s_a5 as a5 };
</script>

<p>{s_a5}</p>
<div>
	<p>{s_a5}</p>
</div>
