<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	const alts2 = [C8, C9, C10];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="mr"></i>
<C1 />
<C2 />
<D2 />
