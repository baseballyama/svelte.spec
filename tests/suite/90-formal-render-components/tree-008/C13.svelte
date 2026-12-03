<script>
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	const alts5 = [C14, C15];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

{#snippet sn6_0()}<C16 />{/snippet}
{#snippet sn6_1()}<C17 />{/snippet}
{#snippet sn6_2()}<C18 />{/snippet}
<i id="m1.0.0"></i>
<D5 />
{@render (st.s6 == null ? null : [sn6_0, sn6_1, sn6_2][st.s6])?.()}
