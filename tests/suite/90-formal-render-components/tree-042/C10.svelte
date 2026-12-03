<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	setContext('a', 1);
	$effect.pre(() => {
		console.log('init 0.1.0.0 1');
	});
	console.log('keys 0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	const alts4 = [C11, C12, C13];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.1.0.0"></i>
<D4 />
