<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C17 from './C17.svelte';
	setContext('b', 5);
	onMount(() => {
		console.log('run 1.1 1');
	});
	console.log('got 1.1 2 ' + String(getContext('a')));
	console.log('got 1.1 3 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1 4');
		return () => console.log('teardown 1.1 4 ' + (document.getElementById('m1.1') !== null));
	});
	const alts4 = [C12, C17];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.1"></i>
<D4 />
