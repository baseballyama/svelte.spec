<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	console.log('init 0.0 0');
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0 2');
	setContext('c', 9);
	const alts1 = [C2, C3];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
