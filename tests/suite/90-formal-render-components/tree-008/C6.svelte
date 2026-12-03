<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	onDestroy(() => console.log('teardown 0.1.0.0 0 ' + (document.getElementById('m0.1.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null)));
	console.log('got 0.1.0.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.1.0.0 3');
		return () => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

{#snippet sn3_0()}<C8 />{/snippet}
{#snippet sn3_1()}<C9 />{/snippet}
{#snippet sn3_2()}<C10 />{/snippet}
<i id="m0.1.0.0"></i>
<C7 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
