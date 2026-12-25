<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('k', 'c2');
	if (run() && [0,1].includes(run().attempt)) throw new Error('x2');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
</script>

<b>{c_h}</b>
<u>{'l'}</u>
<div>
	<i>{'w'}</i>
	<div>
		<b>{'l'}</b>
	</div>
</div>
