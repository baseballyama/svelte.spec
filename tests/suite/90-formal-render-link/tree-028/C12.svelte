<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	setContext('a', 2);
	setContext('c', 3);
	onMount(() => {
		console.log('run 1.1.1.0 2');
		return () => console.log('teardown 1.1.1.0 2 ' + (document.getElementById('m1.1.1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.1.1.0 3');
		return () => console.log('teardown 1.1.1.0 3 ' + (document.getElementById('m1.1.1.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.1.0 4');
		return () => console.log('teardown 1.1.1.0 4 ' + (document.getElementById('m1.1.1.0') !== null));
	});
	const alts4 = [C13, C14];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.1.1.0"></i>
<D4 />
<C15 />
