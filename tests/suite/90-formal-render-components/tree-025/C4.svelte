<script>
	import { getAllContexts, hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onDestroy(() => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null)));
	console.log('had 0.1.0 1 ' + hasContext('c'));
	console.log('had 0.1.0 2 ' + hasContext('a'));
	console.log('keys 0.1.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.1.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn3_0()}<C5 />{/snippet}
{#snippet sn3_1()}<C6 />{/snippet}
{#snippet sn3_2()}<C7 />{/snippet}
<i id="m0.1.0"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
<C8 />
