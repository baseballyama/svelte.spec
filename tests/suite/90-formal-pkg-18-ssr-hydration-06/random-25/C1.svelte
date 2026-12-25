<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q1: p_q1 } = $props();
	setContext('k', 'c1');
	setContext('h', getContext('k'));
	const c_z = getContext('z');
	let s_a1 = $state('l');
	let s_b1 = $state(c_z);
	export { s_a1 as a1, s_b1 as b1 };
</script>

<b>{'u'}</b>
