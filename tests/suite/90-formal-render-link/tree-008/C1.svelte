<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
	let { sn0_0, sn0_1 } = $props();
	setContext('a', 9);
	console.log('init 0 1');
	console.log('keys 0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0 3 ' + String(getContext('b')));
	console.log('keys 0 4 ' + [...getAllContexts().keys()].join(','));
	const alts1 = [C7, C9];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
<D1 />
