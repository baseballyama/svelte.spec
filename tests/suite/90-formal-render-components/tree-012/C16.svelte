<script>
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	import C24 from './C24.svelte';
	import C28 from './C28.svelte';
	import C30 from './C30.svelte';
	const alts9 = [C28, C30];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

{#snippet sn5_0()}<C17 />{/snippet}
{#snippet sn5_1()}<C19 />{/snippet}
{#snippet sn5_2()}<C24 />{/snippet}
<i id="m1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
<D9 />
