<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';

	let { a: v0 = t('e24', 'fa'), b: v1 } = $props();
	let v2 = $state(v1);
	let v3 = $state(['o']);
	let v4 = $state('c&d');
</script>

<u>{t('e27', text('b') + text(fail(v1)))}</u>
