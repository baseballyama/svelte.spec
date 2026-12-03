<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C17 from './C17.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 8);
	const alts0 = [C3, C4, C17];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<C1 />
<D0 />
