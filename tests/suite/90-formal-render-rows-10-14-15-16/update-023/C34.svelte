<script>
	import { st } from './state.svelte.js';
	import C35 from './C35.svelte';
	import C36 from './C36.svelte';
	import C37 from './C37.svelte';
</script>

{#snippet sn14_0()}<C35 />{/snippet}
{#snippet sn14_1()}<C36 />{/snippet}
{#snippet sn14_2()}<C37 />{/snippet}
<i id="m2.2.1.0"></i>
{@render (st.s14 == null ? null : [sn14_0, sn14_1, sn14_2][st.s14])?.()}
