<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C3.0 had ' + hasContext('a'));
	console.log('C3.1 had ' + hasContext('a'));
</script>

{@render s0()}
