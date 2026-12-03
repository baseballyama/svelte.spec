<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C13 from './C13.svelte';
	onDestroy(() => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null)));
	const alts4 = [C9, C10];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.1"></i>
<D4 />
{#if st.s5 === 0}<C13 />{/if}
