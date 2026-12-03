<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 6);
	console.log('C1.1 had ' + hasContext('a'));
	console.log('C1.2 got ' + show(getContext('a')));
</script>

{@render s1()}
{@render s0()}
