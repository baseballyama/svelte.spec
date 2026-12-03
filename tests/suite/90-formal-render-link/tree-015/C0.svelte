<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	import C11 from './C11.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	const alts0 = [C1, C6, C11];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
<C16>{#snippet sn5_0()}<C17 />{/snippet}{#snippet sn5_1()}<C19 />{/snippet}</C16>
