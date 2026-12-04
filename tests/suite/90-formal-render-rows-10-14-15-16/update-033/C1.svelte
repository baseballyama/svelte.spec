<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	setContext('c', 8);
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	onMount(() => {
		console.log('run 0.0 2');
	});
	$effect.pre(() => {
		console.log('init 0.0 3');
	});
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
	onMount(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
	const alts2 = [C6, C9, C11];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0"></i>
<C2 />
<D2 />
