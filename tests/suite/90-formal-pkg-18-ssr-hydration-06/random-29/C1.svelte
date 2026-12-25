<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('h', 'c1');
	setContext('h', getContext('k'));
	const c_k = getContext('k');
	let s_a1 = $state('v');
	let s_b1 = $state(c_k);
	export { s_a1 as a1, s_b1 as b1 };
</script>

<i>{'v'}</i>
