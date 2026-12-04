<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C34 from './C34.svelte';
	import C35 from './C35.svelte';
	import C36 from './C36.svelte';
	console.log('init 2.2 0');
	console.log('got 2.2 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.2 2');
	});
	console.log('had 2.2 3 ' + hasContext('a'));
</script>

{#snippet sn12_0()}<C35 />{/snippet}
{#snippet sn12_1()}<C36 />{/snippet}
<i id="m2.2"></i>
{#if st.s11 === 0}<C34 />{/if}
{@render (st.s12 == null ? null : [sn12_0, sn12_1][st.s12])?.()}
