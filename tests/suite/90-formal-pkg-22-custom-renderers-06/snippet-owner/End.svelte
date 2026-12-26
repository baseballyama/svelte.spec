<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import Leaf from './Leaf.svelte';
	let { s, c } = $props();
	enter("component End");
</script>
{@render s?.()}<end>{@render c?.()}</end><Leaf s={s} c={c} />
