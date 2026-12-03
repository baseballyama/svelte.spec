<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	console.log('got 2.1.0 0 ' + String(getContext('a')));
	console.log('keys 2.1.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.1.0 2 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 2.1.0 3');
		return () => console.log('teardown 2.1.0 3 ' + (document.getElementById('m2.1.0') !== null));
	});
	const alts2 = [C7, C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m2.1.0"></i>
<D2 />
