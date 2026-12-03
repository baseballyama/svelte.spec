<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C8 from './C8.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	const alts0 = [C1, C2, C3];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts4 = [C8, C18];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="mr"></i>
<D0 />
<D4 />
<C19 />
