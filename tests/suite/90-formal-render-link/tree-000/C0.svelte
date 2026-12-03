<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C19 from './C19.svelte';
	console.log('init r 0');
	onMount(() => {
		console.log('run r 1');
	});
	setContext('a', 3);
	const alts0 = [C1, C9, C10];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts4 = [C11, C19];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="mr"></i>
<D0 />
<D4 />
