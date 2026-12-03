<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	setContext('b', 1);
	console.log('init r 1');
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C11 />{/snippet}
{#snippet sn0_2()}<C13 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<C14 />
