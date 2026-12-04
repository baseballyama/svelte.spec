<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	$effect(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
	const alts1 = [C3, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.1"></i>
<D1 />
