<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 9);
</script>

{@render s0()}
{@render s1()}
