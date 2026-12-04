<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	onDestroy(() => console.log('teardown 1.1.1.1 0 ' + (document.getElementById('m1.1.1.1') !== null)));
	console.log('keys 1.1.1.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1.1.1 2');
	setContext('a', 1);
	$effect(() => {
		console.log('run 1.1.1.1 4');
		return () => console.log('teardown 1.1.1.1 4 ' + (document.getElementById('m1.1.1.1') !== null));
	});
	const alts6 = [C19, C20];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m1.1.1.1"></i>
<D6 />
