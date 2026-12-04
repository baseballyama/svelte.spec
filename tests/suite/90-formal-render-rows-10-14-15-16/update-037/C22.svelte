<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C31 from './C31.svelte';
	import C34 from './C34.svelte';
	$effect.pre(() => {
		console.log('init 1.2 0');
	});
	setContext('a', 1);
	const alts8 = [C24, C31, C34];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m1.2"></i>
{#if st.s7 === 0}<C23 />{/if}
<D8 />
