<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C8 from './C8.svelte';
	import C11 from './C11.svelte';
	console.log('got 0.0 0 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('got 0.0 3 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C8 />{/snippet}
{#snippet sn1_2()}<C11 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
