<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('got 0.0.1 0 ' + String(getContext('a')));
	const alts2 = [C5, C6];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D2 />
<C7 />
