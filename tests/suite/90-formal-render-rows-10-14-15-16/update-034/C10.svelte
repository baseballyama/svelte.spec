<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	$effect.pre(() => {
		console.log('init 2.2 0');
	});
	onDestroy(() => console.log('teardown 2.2 1 ' + (document.getElementById('m2.2') !== null)));
	const alts4 = [C12, C14];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m2.2"></i>
{#if st.s3 === 0}<C11 />{/if}
<D4 />
