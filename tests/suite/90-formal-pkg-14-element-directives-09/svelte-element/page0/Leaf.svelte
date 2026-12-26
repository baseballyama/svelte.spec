<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { fns } = $props();
	$effect.pre(callback('pre p1'));
	$effect(callback('e2()', '~e2'));
</script>

<div use:fns.a7></div>
