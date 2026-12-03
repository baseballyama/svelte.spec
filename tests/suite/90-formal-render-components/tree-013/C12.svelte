<script>
	import { getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('had 2.1.0.0 0 ' + hasContext('c'));
	console.log('got 2.1.0.0 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.1.0.0 2');
		return () => console.log('teardown 2.1.0.0 2 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 2.1.0.0 3');
		return () => console.log('teardown 2.1.0.0 3 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

{#snippet sn5_0()}<C13 />{/snippet}
{#snippet sn5_1()}<C14 />{/snippet}
{#snippet sn5_2()}<C15 />{/snippet}
<i id="m2.1.0.0"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
