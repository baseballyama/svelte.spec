<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	onDestroy(() => console.log('teardown r 0 ' + (document.getElementById('mr') !== null)));
	$effect(() => {
		console.log('run r 1');
	});
	$effect.pre(() => {
		console.log('init r 2');
	});
	console.log('got r 3 ' + String(getContext('b')));
</script>

{#snippet sn0_0()}<C3 />{/snippet}
{#snippet sn0_1()}<C5 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
