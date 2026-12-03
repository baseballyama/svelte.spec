<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	$effect(() => {
		console.log('run 1.0.0.1 0');
		return () => console.log('teardown 1.0.0.1 0 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.1 1');
		return () => console.log('teardown 1.0.0.1 1 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	console.log('keys 1.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 7);
	$effect(() => {
		console.log('run 1.0.0.1 4');
		return () => console.log('teardown 1.0.0.1 4 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	const alts2 = [C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m1.0.0.1"></i>
<C7 />
<D2 />
