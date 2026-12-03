<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	console.log('got 0.1.0 0 ' + String(getContext('c')));
	console.log('had 0.1.0 1 ' + hasContext('a'));
	console.log('init 0.1.0 2');
	console.log('keys 0.1.0 3 ' + [...getAllContexts().keys()].join(','));
	const alts5 = [C10, C11];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m0.1.0"></i>
<D5 />
{#if st.s6 === 0}<C12 />{/if}
