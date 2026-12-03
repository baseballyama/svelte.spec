<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	onMount(() => {
		console.log('run 0.0 0');
	});
	console.log('got 0.0 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('got 0.0 3 ' + String(getContext('a')));
	console.log('got 0.0 4 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
	const alts1 = [C2, C3];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
<C5 />
