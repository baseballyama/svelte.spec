<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	setContext('a', 8);
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	console.log('got 0.0 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C3 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
