<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let { sn2_0, sn2_1 } = $props();
	console.log('init 0.0.0 0');
	$effect(() => {
		console.log('run 0.0.0 1');
	});
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
	setContext('c', 5);
	const alts1 = [C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
