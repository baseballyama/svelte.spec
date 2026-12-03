<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	$effect(() => {
		console.log('run 0.0.0 0');
		return () => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null));
	});
	console.log('keys 0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C4 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
{#snippet sn1_2()}<C6 />{/snippet}
<i id="m0.0.0"></i>
<C3 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
