<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	onDestroy(() => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null)));
	console.log('got 0.1.0 1 ' + String(getContext('c')));
	const alts5 = [C17, C18];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m0.1.0"></i>
<D5 />
