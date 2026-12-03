<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
</script>

{#snippet sn4_0()}<C14 />{/snippet}
{#snippet sn4_1()}<C16 />{/snippet}
<i id="m1.1"></i>
<C13 />
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
