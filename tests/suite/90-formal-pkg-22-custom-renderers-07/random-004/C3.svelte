<svelte:options customRenderer="./a.js" />
<script>
	import { oops } from './record.js';
	let { s, t, b, c, l, e, f } = $props();
</script>
<section>{oops(e, 'e')}</section>{s}{s}
