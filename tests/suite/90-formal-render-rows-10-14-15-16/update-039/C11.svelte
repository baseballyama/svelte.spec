<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C15 from './C15.svelte';
	import C18 from './C18.svelte';
	import C21 from './C21.svelte';
	console.log('keys 1.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	setContext('b', 3);
	$effect(() => {
		console.log('run 1.1 3');
		return () => console.log('teardown 1.1 3 ' + (document.getElementById('m1.1') !== null));
	});
	const alts4 = [C15, C18, C21];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.1"></i>
<C12 />
<D4 />
