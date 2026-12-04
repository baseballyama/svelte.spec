<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 2.1.0.0 0');
	});
	onMount(() => {
		console.log('run 2.1.0.0 1');
	});
	$effect(() => {
		console.log('run 2.1.0.0 2');
		return () => console.log('teardown 2.1.0.0 2 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	const alts8 = [C23, C24, C25];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.1.0.0"></i>
<D8 />
{#if st.s9 === 0}<C26 />{/if}
