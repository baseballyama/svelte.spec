<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	onDestroy(() => console.log('teardown 2.0.1.0 0 ' + (document.getElementById('m2.0.1.0') !== null)));
	$effect(() => {
		console.log('run 2.0.1.0 1');
	});
	onDestroy(() => console.log('teardown 2.0.1.0 2 ' + (document.getElementById('m2.0.1.0') !== null)));
	const alts9 = [C23, C24];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

<i id="m2.0.1.0"></i>
<D9 />
