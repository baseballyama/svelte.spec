<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	console.log('got 2.0.1 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.0.1 1');
		return () => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null));
	});
	const alts8 = [C24, C25];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.0.1"></i>
<D8 />
