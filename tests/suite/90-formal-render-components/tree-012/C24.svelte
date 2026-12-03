<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	$effect(() => {
		console.log('run 1.0.2 0');
		return () => console.log('teardown 1.0.2 0 ' + (document.getElementById('m1.0.2') !== null));
	});
	console.log('got 1.0.2 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.0.2 2');
		return () => console.log('teardown 1.0.2 2 ' + (document.getElementById('m1.0.2') !== null));
	});
	const alts8 = [C25, C26, C27];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m1.0.2"></i>
<D8 />
