<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q3: p_q3 } = $props();
	setContext('h', p_q3);
	const c_h = getContext('h');
	const c_k = getContext('k');
	let s_a3 = $state(c_k);
	export { s_a3 as a3 };
</script>

<p>{c_h}</p>
<u>{s_a3}</u>
<div>
	<b>{'v'}</b>
	<u>{p_q3}</u>
	<u>{s_a3}</u>
</div>
