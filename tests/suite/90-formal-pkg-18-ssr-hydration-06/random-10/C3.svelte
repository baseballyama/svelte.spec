<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('h', 'c3');
	const c_z = getContext('z');
	let s_a3 = $state(c_z);
	export { s_a3 as a3 };
</script>

<i>{s_a3}</i>
