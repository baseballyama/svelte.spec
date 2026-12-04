<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	onDestroy(() => console.log('teardown r 0 ' + (document.getElementById('mr') !== null)));
	console.log('init r 1');
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C10 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
