<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, children } = $props();
	$effect(callback('e4()', '~e4'));
</script>

text{#key n}text{n}{n}{/key}{@render children()}
