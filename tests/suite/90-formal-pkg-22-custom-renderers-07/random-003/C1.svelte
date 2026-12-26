<svelte:options customRenderer="./a.js" />
<script>
	import { oops } from './record.js';
	let { s, t, b, c, l, e, f, children } = $props();
</script>
{oops(f, 'f')}{t}{@render children()}
