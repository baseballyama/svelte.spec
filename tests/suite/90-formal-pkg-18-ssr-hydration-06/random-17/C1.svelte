<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q1: p_q1 } = $props();
	setContext('h', getContext('k'));
	const c_z = getContext('z');
	let s_a1 = $state(c_z);
	export { s_a1 as a1 };
</script>

<p>{s_a1}</p>
<u>{p_q1}</u>
<div>
	<p>{'u'}</p>
	<u>{'w'}</u>
</div>
