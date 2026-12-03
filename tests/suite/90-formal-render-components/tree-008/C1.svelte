<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('init 0.0 0');
	console.log('got 0.0 1 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
	$effect(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
	const alts1 = [C2, C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
