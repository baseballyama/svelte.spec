<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 0.1 0');
	});
	onMount(() => {
		console.log('run 0.1 1');
	});
	onMount(() => {
		console.log('run 0.1 2');
	});
	setContext('a', 9);
	onMount(() => {
		console.log('run 0.1 4');
	});
	$effect(() => {
		console.log('run 0.1 5');
		return () => console.log('teardown 0.1 5 ' + (document.getElementById('m0.1') !== null));
	});
	const alts1 = [C3, C4, C8];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.1"></i>
<D1 />
