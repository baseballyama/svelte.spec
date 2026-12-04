<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	const alts0 = [C1, C8];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
<C16 />
