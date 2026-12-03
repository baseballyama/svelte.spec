<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('keys 2.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 2.0.0 1 ' + hasContext('a'));
	const alts4 = [C13, C14, C15];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m2.0.0"></i>
<D4 />
