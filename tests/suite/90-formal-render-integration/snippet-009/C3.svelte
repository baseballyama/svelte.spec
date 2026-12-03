<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 18);
	console.log('C3.1 got ' + show(getContext('b')));
	console.log('C3.2 got ' + show(getContext('a')));
	setContext('b', 2);
</script>


