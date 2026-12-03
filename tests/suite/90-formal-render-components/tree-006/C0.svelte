<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C7 from './C7.svelte';
	import C12 from './C12.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C26 from './C26.svelte';
	setContext('c', 2);
	console.log('got r 1 ' + String(getContext('a')));
	const alts6 = [C21, C26];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

{#snippet sn2_0()}<C7 />{/snippet}
{#snippet sn2_1()}<C12 />{/snippet}
{#snippet sn2_2()}<C20 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
<D6 />
