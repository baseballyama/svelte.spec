<svelte:options runes />

<script>
	import { text } from './h.js';
	import C5 from './C5.svelte';

	let { a: v0 } = $props();
	let v1 = $state(text('b') + text(v0));
</script>

<C5 a={v1} b={v0} />
