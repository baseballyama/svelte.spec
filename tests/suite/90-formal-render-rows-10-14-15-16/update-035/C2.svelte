<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('keys 0.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0 2');
		return () => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null));
	});
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0 4');
	});
	const alts0 = [C3, C4];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0.0"></i>
<D0 />
<C5 />
