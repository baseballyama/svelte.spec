<script>
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	const alts7 = [C20, C21];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m1.0"></i>
{#if st.s6 === 0}<C19 />{/if}
<D7 />
