<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C7 from './C7.svelte';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import C17 from './C17.svelte';
	import C22 from './C22.svelte';
	import C27 from './C27.svelte';
	console.log('got r 0 ' + String(getContext('c')));
	console.log('got r 1 ' + String(getContext('b')));
	console.log('got r 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown r 3 ' + (document.getElementById('mr') !== null)));
	setContext('a', 4);
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C7 />{/snippet}
{#snippet sn0_2()}<C10 />{/snippet}
{#snippet sn6_0()}<C14 />{/snippet}
{#snippet sn6_1()}<C17 />{/snippet}
{#snippet sn6_2()}<C22 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
{@render (st.s6 == null ? null : [sn6_0, sn6_1, sn6_2][st.s6])?.()}
<C27 />
