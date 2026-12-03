<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C16 from './C16.svelte';
	const alts2 = [C7, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C2 />{/snippet}
{#snippet sn0_2()}<C3 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<D2 />
{#if st.s7 === 0}<C16 />{/if}
