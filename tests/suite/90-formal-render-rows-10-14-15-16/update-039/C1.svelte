<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('init 0 0');
	onMount(() => {
		console.log('run 0 1');
	});
	console.log('init 0 2');
	onMount(() => {
		console.log('run 0 3');
	});
	onMount(() => {
		console.log('run 0 4');
	});
	const alts1 = [C6, C7];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0"></i>
<C2 />
<D1 />
