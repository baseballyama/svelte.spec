<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	onMount(() => {
		console.log('run 2.1.1 0');
		return () => console.log('teardown 2.1.1 0 ' + (document.getElementById('m2.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.1.1 1');
	});
	console.log('keys 2.1.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.1.1 3 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 2.1.1 4');
	});
</script>

{#snippet sn10_0()}<C28 />{/snippet}
{#snippet sn10_1()}<C29 />{/snippet}
<i id="m2.1.1"></i>
{@render (st.s10 == null ? null : [sn10_0, sn10_1][st.s10])?.()}
{#if st.s11 === 0}<C30 />{/if}
