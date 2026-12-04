<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	onMount(() => {
		console.log('run 1.2.1.0 0');
	});
	console.log('got 1.2.1.0 1 ' + String(getContext('a')));
	console.log('got 1.2.1.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.2.1.0 3');
		return () => console.log('teardown 1.2.1.0 3 ' + (document.getElementById('m1.2.1.0') !== null));
	});
	const alts9 = [C25, C26, C27];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

{#snippet sn10_0()}<C28 />{/snippet}
{#snippet sn10_1()}<C29 />{/snippet}
{#snippet sn10_2()}<C30 />{/snippet}
<i id="m1.2.1.0"></i>
<D9 />
{@render (st.s10 == null ? null : [sn10_0, sn10_1, sn10_2][st.s10])?.()}
