<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C14 from './C14.svelte';
	import C18 from './C18.svelte';
	onDestroy(() => console.log('teardown 1.2 0 ' + (document.getElementById('m1.2') !== null)));
	$effect.pre(() => {
		console.log('init 1.2 1');
	});
	onDestroy(() => console.log('teardown 1.2 2 ' + (document.getElementById('m1.2') !== null)));
	console.log('got 1.2 3 ' + String(getContext('b')));
	const alts2 = [C11, C14, C18];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m1.2"></i>
<D2 />
