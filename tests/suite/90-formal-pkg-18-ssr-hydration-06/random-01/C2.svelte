<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let s_a2 = $state('l');
	let s_b2 = $state('l');
	export { s_a2 as a2, s_b2 as b2 };
</script>

<b>{s_b2}</b>
