<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0 0');
	});
	onMount(() => {
		console.log('run 0.0.1.0 1');
	});
	console.log('init 0.0.1.0 2');
	$effect(() => {
		console.log('run 0.0.1.0 3');
		return () => console.log('teardown 0.0.1.0 3 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	const alts3 = [C7, C8];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
	const alts4 = [C9, C10, C11];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.0.1.0"></i>
<D3 />
<D4 />
