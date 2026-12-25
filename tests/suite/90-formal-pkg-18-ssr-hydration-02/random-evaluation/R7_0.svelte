<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let v0 = $state(text(text('b') + text('b')) + text(text('a') + text('c&d')));
</script>

<u>{t('e1', 'b')}</u>
