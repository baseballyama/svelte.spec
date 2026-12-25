<svelte:options runes />

<script>
	import { t, text, push } from './h.js';

	let { a: v0, b: v1 } = $props();
	let v2 = $state(['o']);
	t('s2', (push(v2, v1), v0));
	let v3 = $state(text('c&d') + text(text(v1) + text(v0)));
</script>

<u>{v3}</u>
