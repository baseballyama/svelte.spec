<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	onMount(() => {
		console.log('run 0.2.0.0 0');
		return () => console.log('teardown 0.2.0.0 0 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.2.0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.2.0.0 2');
	});
	console.log('got 0.2.0.0 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.2.0.0 4');
		return () => console.log('teardown 0.2.0.0 4 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.2.0.0 5');
		return () => console.log('teardown 0.2.0.0 5 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	const alts8 = [C17, C18];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m0.2.0.0"></i>
<C16 />
<D8 />
