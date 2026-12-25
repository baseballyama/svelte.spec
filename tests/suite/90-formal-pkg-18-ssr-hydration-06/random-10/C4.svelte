<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q4: p_q4 } = $props();
	setContext('k', 'c4');
	if (run() && [0].includes(run().attempt)) throw new Error('x4');
	setContext('h', getContext('k'));
	let s_a4 = $state('l');
	export { s_a4 as a4 };
</script>

<i>{s_a4}</i>
