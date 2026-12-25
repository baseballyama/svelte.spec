<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('k', 'c3');
	const c_k = getContext('k');
	const c_z = getContext('z');
	let s_a3 = $state(c_k);
	let s_b3 = $state(c_z);
	export { s_a3 as a3, s_b3 as b3 };
</script>

<i>{s_a3}</i>
