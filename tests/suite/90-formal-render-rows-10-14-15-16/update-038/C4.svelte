<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('got 0.1.0.1 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.1.0.1 1');
		return () => console.log('teardown 0.1.0.1 1 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

{#snippet sn2_0()}<C5 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
<i id="m0.1.0.1"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
<C7 />
