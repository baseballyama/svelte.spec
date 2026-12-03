<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C26 from './C26.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	import C32 from './C32.svelte';
	$effect.pre(() => {
		console.log('init 2.2 0');
	});
	$effect.pre(() => {
		console.log('init 2.2 1');
	});
	console.log('keys 2.2 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 2.2 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.2 4 ' + (document.getElementById('m2.2') !== null)));
</script>

{#snippet sn10_0()}<C26 />{/snippet}
{#snippet sn10_1()}<C30 />{/snippet}
{#snippet sn12_0()}<C31 />{/snippet}
{#snippet sn12_1()}<C32 />{/snippet}
<i id="m2.2"></i>
{@render (st.s10 == null ? null : [sn10_0, sn10_1][st.s10])?.()}
{@render (st.s12 == null ? null : [sn12_0, sn12_1][st.s12])?.()}
