<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C8 from './C8.svelte';
	setContext('a', 5);
	setContext('c', 3);
	const alts2 = [C4, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="mr"></i>
<C1 />
{#if st.s0 === 0}<C2 />{/if}
<D2 />
