<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	setContext('c', 6);
	console.log('got 1.0.0 1 ' + String(getContext('c')));
	const alts4 = [C9, C10];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.0.0"></i>
<C8 />
<D4 />
