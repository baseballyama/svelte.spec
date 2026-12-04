<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C11 from './C11.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got r 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
	const alts0 = [C1, C2];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts1 = [C3, C11];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="mr"></i>
<D0 />
<D1 />
