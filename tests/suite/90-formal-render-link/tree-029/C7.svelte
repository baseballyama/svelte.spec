<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	let { sn3_0, sn3_1, sn3_2 } = $props();
	$effect.pre(() => {
		console.log('init 0.0.1 0');
	});
	$effect(() => {
		console.log('run 0.0.1 1');
		return () => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null));
	});
	console.log('had 0.0.1 2 ' + hasContext('a'));
	console.log('keys 0.0.1 3 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 4);
</script>

{#snippet sn4_0()}<C11 />{/snippet}
{#snippet sn4_1()}<C12 />{/snippet}
<i id="m0.0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
