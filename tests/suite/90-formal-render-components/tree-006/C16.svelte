<script>
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	const alts5 = [C17, C18];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.1.1.1"></i>
<D5 />
<C19 />
