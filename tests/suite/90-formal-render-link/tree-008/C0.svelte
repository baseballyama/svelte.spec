<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C10 from './C10.svelte';
	import C20 from './C20.svelte';
	setContext('b', 5);
</script>

<i id="mr"></i>
<C1>{#snippet sn0_0()}<C2 />{/snippet}{#snippet sn0_1()}<C4 />{/snippet}</C1>
{#if st.s2 === 0}<C10 />{/if}
{#if st.s7 === 0}<C20 />{/if}
