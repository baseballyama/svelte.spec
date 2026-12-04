<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C8 from './C8.svelte';
	console.log('had 0.0 0 ' + hasContext('a'));
	$effect(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C3 />{/snippet}
{#snippet sn1_2()}<C8 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
