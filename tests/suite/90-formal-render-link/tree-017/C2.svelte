<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	const alts2 = [C3, C4];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.0.0"></i>
<D2 />
