<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	$effect(() => {
		console.log('run r 0');
	});
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C2 />{/snippet}
{#snippet sn3_0()}<C6 />{/snippet}
{#snippet sn3_1()}<C11 />{/snippet}
{#snippet sn5_0()}<C12 />{/snippet}
{#snippet sn5_1()}<C14 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
