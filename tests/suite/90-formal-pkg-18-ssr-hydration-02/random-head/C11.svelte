<svelte:options runes />

<script>
	import { text } from './h.js';

	let { a: v0 = 'fa', b: v1 } = $props();
	let v2 = $state(text(v0) + text(text(v0) + text(v0)));
</script>

<svelte:head><meta name={text('a') + text(v1)} /><meta name={text('c&d') + text('a')} /></svelte:head><u>{v1}</u><u>{text('b') + text('b')}</u>
