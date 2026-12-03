<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	onDestroy(() => console.log('teardown 0.0.1 0 ' + (document.getElementById('m0.0.1') !== null)));
	console.log('keys 0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 4);
</script>

{#snippet sn1_0()}<C6 />{/snippet}
{#snippet sn1_1()}<C7 />{/snippet}
<i id="m0.0.1"></i>
<C5 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
