<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run 0.1.1 0');
	});
	console.log('init 0.1.1 1');
	onDestroy(() => console.log('teardown 0.1.1 2 ' + (document.getElementById('m0.1.1') !== null)));
	onMount(() => {
		console.log('run 0.1.1 3');
	});
	const alts2 = [C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.1.1"></i>
<D2 />
