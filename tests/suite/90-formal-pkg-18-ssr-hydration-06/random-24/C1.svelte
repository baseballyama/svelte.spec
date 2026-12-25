<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	if (run() && [0,1].includes(run().attempt)) throw new Error('x1');
	const c_z = getContext('z');
	let s_a1 = $state('v');
	export { s_a1 as a1 };
</script>

<p>{c_z}</p>
