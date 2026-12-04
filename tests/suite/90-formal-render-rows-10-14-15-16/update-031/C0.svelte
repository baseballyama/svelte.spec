<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	setContext('a', 6);
	console.log('init r 1');
	console.log('keys r 2 ' + [...getAllContexts().keys()].join(','));
	console.log('had r 3 ' + hasContext('c'));
	const alts2 = [C5, C11];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="mr"></i>
<C1 />
<D2 />
<C12 />
