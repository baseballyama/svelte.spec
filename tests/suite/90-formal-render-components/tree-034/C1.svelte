<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C8 from './C8.svelte';
	setContext('b', 9);
	onDestroy(() => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
	const alts1 = [C2, C8];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
