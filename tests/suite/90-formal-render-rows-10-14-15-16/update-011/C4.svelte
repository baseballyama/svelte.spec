<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	setContext('b', 1);
	console.log('got 1.0.0 1 ' + String(getContext('c')));
	const alts3 = [C8, C9, C10];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

{#snippet sn2_0()}<C5 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
{#snippet sn2_2()}<C7 />{/snippet}
<i id="m1.0.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
<D3 />
