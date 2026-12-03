<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	console.log('got 2.0 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 2.0 1');
	});
	onMount(() => {
		console.log('run 2.0 2');
	});
	const alts5 = [C21, C22, C23];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m2.0"></i>
<D5 />
