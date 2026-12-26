<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	let { q } = $props();
	enter("component C2");
</script>
y<cell>{#if true}<C3 />{@render q?.()}{/if}</cell>
