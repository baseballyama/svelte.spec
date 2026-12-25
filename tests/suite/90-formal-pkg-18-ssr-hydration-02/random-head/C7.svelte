<svelte:options runes css="injected" />

<script>
	import { text } from './h.js';
	import C8 from './C8.svelte';

	let { a: v0 } = $props();
	let v1 = $state('a');
</script>

<svelte:element this={'section'} class:on={true}>{v1}</svelte:element>{#key text(v0) + text(v0)}<i data-x={v0} style:color={'red'}>{'a'}</i>{/key}<C8 a={v1} />

<style>
	:global(p) {
		--c1: 1;
	}
</style>
