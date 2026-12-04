<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	onDestroy(() => console.log('teardown 0.1.0.0 0 ' + (document.getElementById('m0.1.0.0') !== null)));
	const alts6 = [C17, C18];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m0.1.0.0"></i>
<C16 />
<D6 />
