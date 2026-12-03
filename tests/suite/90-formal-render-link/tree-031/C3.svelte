<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('had 1.0 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn2_0()}<C4 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
{#snippet sn2_2()}<C7 />{/snippet}
<i id="m1.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
