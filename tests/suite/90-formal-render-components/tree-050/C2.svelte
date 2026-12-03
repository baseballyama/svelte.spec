<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	$effect.pre(() => {
		console.log('init 1 0');
	});
	console.log('init 1 1');
	$effect.pre(() => {
		console.log('init 1 2');
	});
	onMount(() => {
		console.log('run 1 3');
		return () => console.log('teardown 1 3 ' + (document.getElementById('m1') !== null));
	});
	const alts1 = [C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m1"></i>
<D1 />
