<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	setContext('c', 7);
	const alts1 = [C5, C6];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m1.0.0"></i>
<C4 />
<D1 />
