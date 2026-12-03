<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('init 0.0 0');
	console.log('init 0.0 1');
	setContext('b', 3);
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
	onMount(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
	const alts0 = [C3, C4];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0.0"></i>
<D0 />
