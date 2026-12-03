<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	onDestroy(() => console.log('teardown 1 0 ' + (document.getElementById('m1') !== null)));
</script>

{#snippet sn7_0()}<C22 />{/snippet}
{#snippet sn7_1()}<C23 />{/snippet}
{#snippet sn7_2()}<C24 />{/snippet}
<i id="m1"></i>
{#if st.s6 === 0}<C20 />{/if}
{@render (st.s7 == null ? null : [sn7_0, sn7_1, sn7_2][st.s7])?.()}
