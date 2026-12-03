<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C27 from './C27.svelte';
	$effect.pre(() => {
		console.log('init 2 0');
	});
	$effect.pre(() => {
		console.log('init 2 1');
	});
	onDestroy(() => console.log('teardown 2 2 ' + (document.getElementById('m2') !== null)));
	const alts7 = [C23, C24];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="m2"></i>
<D7 />
<C27 />
