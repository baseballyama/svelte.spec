<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	setContext('a', 1);
	console.log('got 0.2.0 1 ' + String(getContext('a')));
	console.log('had 0.2.0 2 ' + hasContext('c'));
	setContext('b', 3);
	setContext('a', 1);
	const alts4 = [C13, C14, C15];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.2.0"></i>
<D4 />
