<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	console.log('keys 0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	const alts4 = [C10, C11, C12];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.1.1"></i>
<D4 />
{#if st.s5 === 0}<C13 />{/if}
