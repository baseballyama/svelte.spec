<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	console.log('init 2.0.1 0');
	onDestroy(() => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null)));
	console.log('keys 2.0.1 2 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.0.1 3');
	});
	const alts8 = [C21, C22];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.0.1"></i>
<D8 />
<C23 />
