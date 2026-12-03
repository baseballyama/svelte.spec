<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 11);
	console.log('C4.1 got ' + show(getContext('a')));
</script>

{@render s0()}
