<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('got 0.0.1.0 0 ' + String(getContext('c')));
	console.log('got 0.0.1.0 1 ' + String(getContext('a')));
	console.log('got 0.0.1.0 2 ' + String(getContext('b')));
	console.log('keys 0.0.1.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.1.0 4');
		return () => console.log('teardown 0.0.1.0 4 ' + (document.getElementById('m0.0.1.0') !== null));
	});
</script>

{#snippet sn2_0()}<C4 />{/snippet}
{#snippet sn2_1()}<C5 />{/snippet}
<i id="m0.0.1.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
