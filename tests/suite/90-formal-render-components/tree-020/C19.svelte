<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	console.log('init 0.2.0.1 0');
	$effect.pre(() => {
		console.log('init 0.2.0.1 1');
	});
	console.log('got 0.2.0.1 2 ' + String(getContext('a')));
	console.log('init 0.2.0.1 3');
	onMount(() => {
		console.log('run 0.2.0.1 4');
		return () => console.log('teardown 0.2.0.1 4 ' + (document.getElementById('m0.2.0.1') !== null));
	});
	const alts9 = [C20, C21];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

<i id="m0.2.0.1"></i>
<D9 />
