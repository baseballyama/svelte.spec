<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	onMount(() => {
		console.log('run 2.0.0.0 0');
		return () => console.log('teardown 2.0.0.0 0 ' + (document.getElementById('m2.0.0.0') !== null));
	});
	const alts8 = [C23, C24];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.0.0.0"></i>
<D8 />
<C25 />
