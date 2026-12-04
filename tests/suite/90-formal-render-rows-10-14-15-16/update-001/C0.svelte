<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C7 from './C7.svelte';
	import C10 from './C10.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C18 from './C18.svelte';
	import C24 from './C24.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	console.log('had r 1 ' + hasContext('c'));
	console.log('init r 2');
	setContext('a', 5);
	setContext('b', 5);
	const alts7 = [C18, C24];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

<i id="mr"></i>
<C1 />
<C7>{#snippet sn4_0()}<C10 />{/snippet}{#snippet sn4_1()}<C15 />{/snippet}{#snippet sn4_2()}<C16 />{/snippet}</C7>
<D7 />
