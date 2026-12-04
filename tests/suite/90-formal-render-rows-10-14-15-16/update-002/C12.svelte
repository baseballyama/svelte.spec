<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C16 from './C16.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	$effect.pre(() => {
		console.log('init 2.0 0');
	});
	onDestroy(() => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null)));
	$effect(() => {
		console.log('run 2.0 2');
		return () => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null));
	});
	const alts4 = [C13, C16, C18];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m2.0"></i>
<D4 />
{#if st.s5 === 0}<C19 />{/if}
