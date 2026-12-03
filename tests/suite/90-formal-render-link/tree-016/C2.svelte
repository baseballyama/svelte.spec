<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('had 0.0.0 0 ' + hasContext('b'));
	setContext('b', 9);
	console.log('init 0.0.0 2');
	console.log('had 0.0.0 3 ' + hasContext('a'));
	setContext('b', 2);
	onMount(() => {
		console.log('run 0.0.0 5');
		return () => console.log('teardown 0.0.0 5 ' + (document.getElementById('m0.0.0') !== null));
	});
	const alts1 = [C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
	const alts2 = [C5, C6, C7];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.0"></i>
<D1 />
<D2 />
