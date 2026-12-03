<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('init 1.1 0');
	console.log('keys 1.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.1 2 ' + String(getContext('b')));
	console.log('had 1.1 3 ' + hasContext('a'));
	console.log('keys 1.1 4 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.1 5');
		return () => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null));
	});
</script>

{#snippet sn4_0()}<C10 />{/snippet}
{#snippet sn4_1()}<C11 />{/snippet}
<i id="m1.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
