<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C9 from './C9.svelte';
	setContext('c', 9);
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	onMount(() => {
		console.log('run 0.0 3');
	});
	$effect(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
	const alts1 = [C4, C9];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<C2 />
<D1 />
