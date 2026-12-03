<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
	$effect.pre(() => {
		console.log('init 0.1 0');
	});
	console.log('got 0.1 1 ' + String(getContext('a')));
	console.log('keys 0.1 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.1 3 ' + (document.getElementById('m0.1') !== null)));
</script>

{#snippet sn3_0()}<C7 />{/snippet}
{#snippet sn3_1()}<C9 />{/snippet}
<i id="m0.1"></i>
{#if st.s1 === 0}<C3 />{/if}
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
