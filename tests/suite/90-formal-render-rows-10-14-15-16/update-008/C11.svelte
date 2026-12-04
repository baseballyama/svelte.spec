<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	onMount(() => {
		console.log('run 1.0.1 0');
		return () => console.log('teardown 1.0.1 0 ' + (document.getElementById('m1.0.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.1 1');
		return () => console.log('teardown 1.0.1 1 ' + (document.getElementById('m1.0.1') !== null));
	});
	setContext('b', 9);
	onMount(() => {
		console.log('run 1.0.1 3');
		return () => console.log('teardown 1.0.1 3 ' + (document.getElementById('m1.0.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.1 4');
		return () => console.log('teardown 1.0.1 4 ' + (document.getElementById('m1.0.1') !== null));
	});
	const alts4 = [C12, C13];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.0.1"></i>
<D4 />
