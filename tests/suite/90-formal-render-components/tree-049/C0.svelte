<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C13 from './C13.svelte';
	import C20 from './C20.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 5);
	console.log('got r 2 ' + String(getContext('a')));
	const alts0 = [C3, C13];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<C1 />
<D0 />
<C20 />
