<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	console.log('init 0 1');
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
	const alts0 = [C2, C3];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
<C6 />
