<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('k', 'c2');
	if (run() && [0].includes(run().attempt)) throw new Error('x2');
	let s_a2 = $state('l');
	export { s_a2 as a2 };
</script>

<b>{s_a2}</b>
