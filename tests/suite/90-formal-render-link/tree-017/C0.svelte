<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C13 from './C13.svelte';
	import C17 from './C17.svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	console.log('got r 1 ' + String(getContext('b')));
	setContext('c', 1);
	onMount(() => {
		console.log('run r 3');
		return () => console.log('teardown r 3 ' + (document.getElementById('mr') !== null));
	});
	const alts0 = [C1, C5, C13];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts9 = [C23, C24, C25];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

<i id="mr"></i>
<D0 />
<C17 />
<D9 />
