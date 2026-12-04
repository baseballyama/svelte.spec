<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	onMount(() => {
		console.log('run 2.0.0.0 0');
	});
	console.log('init 2.0.0.0 1');
	onDestroy(() => console.log('teardown 2.0.0.0 2 ' + (document.getElementById('m2.0.0.0') !== null)));
	console.log('got 2.0.0.0 3 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2.0.0.0 4');
		return () => console.log('teardown 2.0.0.0 4 ' + (document.getElementById('m2.0.0.0') !== null));
	});
</script>

{#snippet sn5_0()}<C12 />{/snippet}
{#snippet sn5_1()}<C13 />{/snippet}
<i id="m2.0.0.0"></i>
<C11 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
