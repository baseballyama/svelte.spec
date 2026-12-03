<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C19 from './C19.svelte';
	console.log('keys 0.2 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null)));
	console.log('init 0.2 2');
	console.log('init 0.2 3');
	setContext('a', 4);
	$effect(() => {
		console.log('run 0.2 5');
		return () => console.log('teardown 0.2 5 ' + (document.getElementById('m0.2') !== null));
	});
	const alts7 = [C15, C19];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m0.2"></i>
<D7 />
