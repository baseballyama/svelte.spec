<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('k', 'c4');
	if (run() && [0].includes(run().attempt)) throw new Error('x4');
	let s_a4 = $state('l');
	let s_b4 = $state('l');
	export { s_a4 as a4, s_b4 as b4 };
</script>

<p>{s_b4}</p>
