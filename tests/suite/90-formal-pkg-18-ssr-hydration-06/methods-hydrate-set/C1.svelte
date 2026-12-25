<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	let { v: p_v } = $props();
	const c_k = getContext('k');
	let s_m = $state(c_k);
	export { s_m as m };
</script>

<i>{p_v}</i>
<u>{s_m}</u>
