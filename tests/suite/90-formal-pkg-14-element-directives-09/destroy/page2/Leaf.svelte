<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { fns } = $props();
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<div use:fns.a6><div {@attach fns.b7}></div></div>
