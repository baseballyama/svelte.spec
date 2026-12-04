<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	setContext('a', 6);
	onMount(() => {
		console.log('run 0.0.1 1');
		return () => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.1 2 ' + (document.getElementById('m0.0.1') !== null)));
	const alts2 = [C6, C7, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D2 />
