<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('k', p_q2);
	if (run() && [1].includes(run().attempt)) throw new Error('x2');
</script>

<p>{'v'}</p>
<div>
	<i>{p_q2}</i>
	<div>
		<b>{'l'}</b>
		<div>
			<i>{'l'}</i>
			<u>{'l'}</u>
		</div>
	</div>
</div>
