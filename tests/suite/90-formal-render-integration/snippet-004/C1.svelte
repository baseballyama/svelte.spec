<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C3 from './C3.svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 14);
	console.log('C1.1 had ' + hasContext('b'));
</script>

{@render s0()}
<C3 />
