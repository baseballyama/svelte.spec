<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { fns } = $props();
	$effect.pre(callback('pre p4'));
	$effect(callback('e4()', '~e4'));
	$effect(callback('e5()', '~e5'));
</script>

<div use:fns.a7></div>
