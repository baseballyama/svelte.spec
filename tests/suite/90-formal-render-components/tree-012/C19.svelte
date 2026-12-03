<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	console.log('keys 1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.1 1');
	});
	console.log('init 1.0.1 2');
	console.log('keys 1.0.1 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.0.1 4 ' + (document.getElementById('m1.0.1') !== null)));
	onDestroy(() => console.log('teardown 1.0.1 5 ' + (document.getElementById('m1.0.1') !== null)));
	const alts7 = [C21, C22, C23];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m1.0.1"></i>
<C20 />
<D7 />
