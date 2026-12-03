<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('keys 0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	const alts2 = [C6, C7];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D2 />
<C8 />
