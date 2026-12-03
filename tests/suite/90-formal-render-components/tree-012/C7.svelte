<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	onMount(() => {
		console.log('run 0.0.1 0');
		return () => console.log('teardown 0.0.1 0 ' + (document.getElementById('m0.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0.1 1');
	});
	console.log('had 0.0.1 2 ' + hasContext('b'));
	console.log('had 0.0.1 3 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.0.1 4');
	});
	onDestroy(() => console.log('teardown 0.0.1 5 ' + (document.getElementById('m0.0.1') !== null)));
	const alts2 = [C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D2 />
{#if st.s3 === 0}<C10 />{/if}
