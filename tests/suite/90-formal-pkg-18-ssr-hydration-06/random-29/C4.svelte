<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q4: p_q4 } = $props();
	setContext('h', 'c4');
	const c_z = getContext('z');
	let s_a4 = $state(c_z);
	let s_b4 = $state(c_z);
	export { s_a4 as a4, s_b4 as b4 };
</script>

<b>{s_a4}</b>
<div>
	<p>{s_a4}</p>
	<div>
		<b>{s_b4}</b>
	</div>
</div>
