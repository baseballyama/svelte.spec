<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('got 0.0.0 0 ' + String(getContext('c')));
	console.log('had 0.0.0 1 ' + hasContext('b'));
	console.log('keys 0.0.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0.0 3');
	console.log('init 0.0.0 4');
	const alts1 = [C3, C4, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
