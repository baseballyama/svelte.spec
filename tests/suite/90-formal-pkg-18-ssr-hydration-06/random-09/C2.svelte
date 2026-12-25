<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { q2: p_q2 } = $props();
	setContext('k', p_q2);
	let s_a2 = $state('l');
	let s_b2 = $state(p_q2);
	export { s_a2 as a2, s_b2 as b2 };
</script>

<i>{'u'}</i>
