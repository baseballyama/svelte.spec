<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn4_0, sn4_1 } = $props();
	onMount(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
	console.log('got 0.1.0 1 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.1.0 2');
	});
</script>

<i id="m0.1.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
