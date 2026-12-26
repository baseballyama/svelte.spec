<script>
	import { enter } from './record.js';
	let { p, q } = $props();
	enter("component C4");
</script>
{@render p?.()}{@render q?.()}
