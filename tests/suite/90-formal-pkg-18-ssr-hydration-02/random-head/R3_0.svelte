<svelte:options runes css="injected" />

<script>
	import { text } from './h.js';
	import C7 from './C7.svelte';

	let v0 = $state(text(text('b') + text('b')) + text(text('a') + text('x<y')));
</script>

<i data-x={v0}>{text(text(v0) + text(v0)) + text(text(v0) + text(v0))}</i>{@html '<s>h<\/s>'}<C7 a={text(v0) + text(text(v0) + text(v0))} />

<style>
	:global(p) {
		--c2: 1;
	}
</style>
