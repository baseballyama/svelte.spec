<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 1.0 0');
	});
	console.log('got 1.0 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0 2');
	});
</script>

{#snippet sn2_0()}<C4 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
{#snippet sn2_2()}<C8 />{/snippet}
<i id="m1.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
