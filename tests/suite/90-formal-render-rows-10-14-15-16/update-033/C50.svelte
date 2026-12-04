<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C51 from './C51.svelte';
	import C52 from './C52.svelte';
	import C53 from './C53.svelte';
	import C54 from './C54.svelte';
	console.log('got 2.0 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null)));
	onMount(() => {
		console.log('run 2.0 2');
		return () => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null));
	});
	const alts16 = [C51, C52, C53];
	let D16 = $derived(st.s16 == null ? null : alts16[st.s16]);
</script>

<i id="m2.0"></i>
<D16 />
<C54 />
