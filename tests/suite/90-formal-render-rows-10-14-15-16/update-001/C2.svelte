<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	setContext('a', 4);
	console.log('got 0.0.0 1 ' + String(getContext('c')));
	const alts1 = [C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
{#if st.s2 === 0}<C5 />{/if}
