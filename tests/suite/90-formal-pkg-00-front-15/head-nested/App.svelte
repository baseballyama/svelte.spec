<script>
	import { log } from './helpers.js';
	import Outer from './Outer.svelte';
	import Meta from './Meta.svelte';
</script>

<Meta n="1"></Meta><svelte:head><meta name="a" /><title>{log('title', 'T')}</title><Outer></Outer><meta name="b" /></svelte:head><p>{log('body', 'x')}</p>
