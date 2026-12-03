<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C12 from './C12.svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	console.log('got 0.0 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0 2');
		return () => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0 3');
	});
	$effect(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
	const alts2 = [C6, C12];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0"></i>
<C2 />
<D2 />
