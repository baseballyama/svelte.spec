<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn6_0, sn6_1 } = $props();
	$effect(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
	console.log('got 0.1.0 1 ' + String(getContext('a')));
	console.log('init 0.1.0 2');
	setContext('c', 3);
	$effect.pre(() => {
		console.log('init 0.1.0 4');
	});
</script>

<i id="m0.1.0"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
