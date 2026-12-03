<script>
	import { st } from './state.svelte.js';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	console.log('init 2.0.0 0');
	const alts9 = [C28, C29];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

<i id="m2.0.0"></i>
<D9 />
<C30 />
