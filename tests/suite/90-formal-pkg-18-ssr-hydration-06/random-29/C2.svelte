<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C3 from './C3.svelte';
	let { q2: p_q2 } = $props();
	setContext('k', 'c2');
	setContext('h', getContext('k'));
	let s_a2 = $state('l');
	let s_b2 = $state(p_q2);
	export { s_a2 as a2, s_b2 as b2 };
</script>

<i>{s_b2}</i>
<C3 q3={s_b2} />
