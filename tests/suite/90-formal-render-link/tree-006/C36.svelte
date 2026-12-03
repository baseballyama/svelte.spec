<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C37 from './C37.svelte';
	import C38 from './C38.svelte';
	import C39 from './C39.svelte';
	setContext('b', 4);
	setContext('c', 9);
	const alts14 = [C37, C38];
	let D14 = $derived(st.s14 == null ? null : alts14[st.s14]);
</script>

<i id="m2.1"></i>
<D14 />
<C39 />
