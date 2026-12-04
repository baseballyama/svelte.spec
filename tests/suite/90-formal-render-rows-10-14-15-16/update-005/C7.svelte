<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	setContext('c', 1);
	$effect(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	const alts2 = [C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.1.0.0"></i>
<D2 />
{#if st.s3 === 0}<C10 />{/if}
