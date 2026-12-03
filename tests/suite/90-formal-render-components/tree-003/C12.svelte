<script>
	import { hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('init 0.0.1.1 0');
	onMount(() => {
		console.log('run 0.0.1.1 1');
	});
	console.log('had 0.0.1.1 2 ' + hasContext('a'));
	const alts5 = [C14, C15];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m0.0.1.1"></i>
<C13 />
<D5 />
