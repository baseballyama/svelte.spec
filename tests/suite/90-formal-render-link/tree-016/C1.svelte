<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C8 from './C8.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	setContext('b', 2);
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0 3');
	});
	const alts0 = [C2, C8, C12];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts4 = [C13, C16, C17];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0"></i>
<D0 />
<D4 />
