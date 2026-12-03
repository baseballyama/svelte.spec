<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	setContext('c', 8);
	onMount(() => {
		console.log('run 2.0 1');
	});
	const alts1 = [C11, C12, C13];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m2.0"></i>
<D1 />
