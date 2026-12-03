<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	console.log('got 2.0 0 ' + String(getContext('c')));
	const alts7 = [C24, C25, C26];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m2.0"></i>
<D7 />
<C27 />
