<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	$effect(() => {
		console.log('run 2.1 0');
		return () => console.log('teardown 2.1 0 ' + (document.getElementById('m2.1') !== null));
	});
	setContext('a', 2);
	onMount(() => {
		console.log('run 2.1 2');
		return () => console.log('teardown 2.1 2 ' + (document.getElementById('m2.1') !== null));
	});
	console.log('got 2.1 3 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1 4');
	});
	const alts6 = [C25, C26, C27];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
	const alts7 = [C28, C29];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m2.1"></i>
<D6 />
<D7 />
