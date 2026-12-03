<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0.1 0 ' + String(getContext('a')));
	console.log('got 0.0.1 1 ' + String(getContext('c')));
	setContext('b', 3);
	setContext('c', 1);
	console.log('keys 0.0.1 4 ' + [...getAllContexts().keys()].join(','));
	const alts2 = [C4, C5];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D2 />
{#if st.s3 === 0}<C6 />{/if}
