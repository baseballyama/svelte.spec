<script>
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	let { sn0_0, sn0_1, sn0_2 } = $props();
	$effect(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	console.log('init 0.0 1');
</script>

{#snippet sn1_0()}<C6 />{/snippet}
{#snippet sn1_1()}<C7 />{/snippet}
<i id="m0.0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
