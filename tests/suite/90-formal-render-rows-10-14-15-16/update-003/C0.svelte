<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C7 from './C7.svelte';
	import C12 from './C12.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	const alts0 = [C1, C7];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
<C12 />
