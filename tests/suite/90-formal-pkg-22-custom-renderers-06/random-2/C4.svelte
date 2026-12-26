<script>
	import { enter } from './record.js';
	import EnterDom from './EnterDom.svelte';
	let { p, children } = $props();
	enter("component C4");
</script>
{#snippet s5()}<EnterDom what="snippet s5 of C4" />{@render p?.()}{@render children?.()}{/snippet}<box>z</box>{@render s5?.()}
