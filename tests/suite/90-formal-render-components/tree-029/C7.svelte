<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('got 1.1.0.0 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.1.0.0 1 ' + (document.getElementById('m1.1.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 1.1.0.0 2');
	});
	$effect.pre(() => {
		console.log('init 1.1.0.0 3');
	});
	const alts4 = [C8, C9];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
	const alts5 = [C10, C11];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.1.0.0"></i>
<D4 />
<D5 />
