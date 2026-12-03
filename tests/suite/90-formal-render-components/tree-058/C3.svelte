<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	let { sn1_0, sn1_1, sn1_2 } = $props();
	setContext('a', 3);
	console.log('got 2 1 ' + String(getContext('b')));
	console.log('keys 2 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 2 3');
</script>

<i id="m2"></i>
<C4 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
