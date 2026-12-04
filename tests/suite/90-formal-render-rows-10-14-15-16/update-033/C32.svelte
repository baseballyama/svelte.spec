<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C33 from './C33.svelte';
	import C34 from './C34.svelte';
	$effect(() => {
		console.log('run 0.2.1.2 0');
	});
	console.log('keys 0.2.1.2 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.2.1.2 2 ' + (document.getElementById('m0.2.1.2') !== null)));
</script>

{#snippet sn11_0()}<C33 />{/snippet}
{#snippet sn11_1()}<C34 />{/snippet}
<i id="m0.2.1.2"></i>
{@render (st.s11 == null ? null : [sn11_0, sn11_1][st.s11])?.()}
