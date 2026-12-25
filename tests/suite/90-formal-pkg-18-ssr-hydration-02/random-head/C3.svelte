<svelte:options runes />

<script>
	import { text } from './h.js';

	let { a: v0 = 'fa', b: v1 } = $props();
	let v2 = $state(text(v1) + text(v0));
	let v3 = $state(text(v0) + text(v1));
</script>

<meta /><meta name={v3} /><meta name={v0} />
