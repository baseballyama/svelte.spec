<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 2.0.0.1 0');
	});
	console.log('keys 2.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 2.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.0.0.1 3 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.0.0.1 4');
		return () => console.log('teardown 2.0.0.1 4 ' + (document.getElementById('m2.0.0.1') !== null));
	});
	const alts11 = [C25, C26];
	let D11 = $derived(st.s11 == null ? null : alts11[st.s11]);
</script>

{#snippet sn10_0()}<C23 />{/snippet}
{#snippet sn10_1()}<C24 />{/snippet}
<i id="m2.0.0.1"></i>
{@render (st.s10 == null ? null : [sn10_0, sn10_1][st.s10])?.()}
<D11 />
