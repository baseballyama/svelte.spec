<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C22 from './C22.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C32 from './C32.svelte';
	console.log('had 0.2 0 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.2 1');
	});
	$effect(() => {
		console.log('run 0.2 2');
	});
	$effect(() => {
		console.log('run 0.2 3');
		return () => console.log('teardown 0.2 3 ' + (document.getElementById('m0.2') !== null));
	});
	onDestroy(() => console.log('teardown 0.2 4 ' + (document.getElementById('m0.2') !== null)));
	const alts8 = [C24, C25, C32];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m0.2"></i>
<C22 />
<D8 />
