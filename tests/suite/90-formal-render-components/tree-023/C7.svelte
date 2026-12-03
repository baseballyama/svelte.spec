<script>
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	const alts4 = [C11, C12];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

{#snippet sn3_0()}<C8 />{/snippet}
{#snippet sn3_1()}<C9 />{/snippet}
{#snippet sn3_2()}<C10 />{/snippet}
<i id="m0.0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
<D4 />
