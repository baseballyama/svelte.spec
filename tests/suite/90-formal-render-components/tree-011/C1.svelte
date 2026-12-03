<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	console.log('got 0 0 ' + String(getContext('c')));
	const alts0 = [C2, C4, C6];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
<C9 />
