<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
</script>

<i id="mr"></i>
<C1 />
{#if st.s0 === 0}<C2 />{/if}
<C3>{#snippet sn1_0()}<C4 />{/snippet}{#snippet sn1_1()}<C5 />{/snippet}{#snippet sn1_2()}<C6 />{/snippet}</C3>
