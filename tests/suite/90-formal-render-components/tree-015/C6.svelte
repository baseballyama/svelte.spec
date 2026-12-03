<script>
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 2.1.0 0');
	});
	$effect(() => {
		console.log('run 2.1.0 1');
		return () => console.log('teardown 2.1.0 1 ' + (document.getElementById('m2.1.0') !== null));
	});
	const alts1 = [C7, C8];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m2.1.0"></i>
<D1 />
