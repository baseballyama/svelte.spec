<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	$effect.pre(() => {
		console.log('init 2.0 0');
	});
	console.log('got 2.0 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null)));
	const alts4 = [C14, C17];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m2.0"></i>
<D4 />
<C18 />
