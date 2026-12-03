<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	setContext('c', 8);
	console.log('got 1.0.0 1 ' + String(getContext('c')));
	const alts6 = [C17, C18, C19];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m1.0.0"></i>
<D6 />
