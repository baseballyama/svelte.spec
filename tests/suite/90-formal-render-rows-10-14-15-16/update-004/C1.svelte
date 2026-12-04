<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	console.log('got 0 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0 1');
		return () => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null));
	});
	setContext('a', 7);
	const alts0 = [C2, C6, C8];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
