<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	console.log('had 0.0.0 0 ' + hasContext('b'));
	console.log('got 0.0.0 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
	const alts1 = [C3, C4, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
<C6 />
