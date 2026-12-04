<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	console.log('got 0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0 1');
	});
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
	onMount(() => {
		console.log('run 0 3');
	});
	setContext('c', 5);
	const alts0 = [C2, C4];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="m0"></i>
<D0 />
{#if st.s3 === 0}<C6 />{/if}
