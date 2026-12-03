<script>
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	import C9 from './C9.svelte';
	import C12 from './C12.svelte';
	$effect.pre(() => {
		console.log('init 0 0');
	});
</script>

{#snippet sn0_0()}<C2 />{/snippet}
{#snippet sn0_1()}<C5 />{/snippet}
{#snippet sn0_2()}<C9 />{/snippet}
<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<C12 />
