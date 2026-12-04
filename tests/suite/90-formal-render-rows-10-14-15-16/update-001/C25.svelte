<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	onMount(() => {
		console.log('run 2.1.0 0');
	});
	console.log('got 2.1.0 1 ' + String(getContext('a')));
	const alts10 = [C29, C30, C31];
	let D10 = $derived(st.s10 == null ? null : alts10[st.s10]);
</script>

{#snippet sn9_0()}<C26 />{/snippet}
{#snippet sn9_1()}<C27 />{/snippet}
{#snippet sn9_2()}<C28 />{/snippet}
<i id="m2.1.0"></i>
{@render (st.s9 == null ? null : [sn9_0, sn9_1, sn9_2][st.s9])?.()}
<D10 />
