<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	$effect(() => {
		console.log('run 0.0.0 1');
		return () => console.log('teardown 0.0.0 1 ' + (document.getElementById('m0.0.0') !== null));
	});
	const alts1 = [C3, C4, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
