<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	$effect.pre(() => {
		console.log('init 0 0');
	});
	console.log('got 0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
	const alts0 = [C2, C6];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
