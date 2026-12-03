<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null)));
	onMount(() => {
		console.log('run 0.0 1');
	});
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
	$effect(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
	const alts1 = [C2, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
