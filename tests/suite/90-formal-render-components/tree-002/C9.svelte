<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	import C15 from './C15.svelte';
	setContext('a', 3);
	onDestroy(() => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null)));
	const alts5 = [C11, C13, C15];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.0"></i>
{#if st.s4 === 0}<C10 />{/if}
<D5 />
