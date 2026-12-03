<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
	console.log('got 0 0 ' + String(getContext('c')));
	console.log('got 0 1 ' + String(getContext('b')));
	const alts0 = [C2, C7, C9];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
