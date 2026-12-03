<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	let { sn3_0, sn3_1 } = $props();
	console.log('got 0.1.0 0 ' + String(getContext('a')));
	setContext('b', 1);
	console.log('got 0.1.0 2 ' + String(getContext('c')));
	console.log('got 0.1.0 3 ' + String(getContext('b')));
</script>

<i id="m0.1.0"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
<C9 />
