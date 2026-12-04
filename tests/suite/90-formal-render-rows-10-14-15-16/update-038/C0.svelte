<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C15 from './C15.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init r 1');
	});
	console.log('got r 2 ' + String(getContext('c')));
	console.log('got r 3 ' + String(getContext('a')));
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C2 />{/snippet}
{#snippet sn0_2()}<C15 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
