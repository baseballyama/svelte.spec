<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('k', 'c1');
	if (run() && [0,1].includes(run().attempt)) throw new Error('x1');
	let s_a1 = $state('l');
	export { s_a1 as a1 };
</script>

<b>{s_a1}</b>
