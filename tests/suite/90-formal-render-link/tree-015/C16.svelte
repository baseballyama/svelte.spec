<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	let { sn5_0, sn5_1 } = $props();
	setContext('a', 3);
	console.log('keys 1 1 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 3);
</script>

<i id="m1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
<C23 />
