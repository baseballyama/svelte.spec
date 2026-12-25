<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q6: p_q6 } = $props();
	setContext('h', getContext('k'));
</script>

<i>{p_q6}</i>
<div>
	<b>{'v'}</b>
</div>
