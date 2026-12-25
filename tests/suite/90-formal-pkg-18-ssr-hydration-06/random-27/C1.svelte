<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	if (run() && [1].includes(run().attempt)) throw new Error('x1');
	let s_a1 = $state('u');
	export { s_a1 as a1 };
</script>

<i>{s_a1}</i>
<div>
	<b>{s_a1}</b>
</div>
<u>{s_a1}</u>
