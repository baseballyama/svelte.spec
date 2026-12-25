<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0, b: v1 = $bindable() } = $props();
	let v2 = $state('a');
</script>

<span title={t('e12', 'x<y')} data-x={t('e13', text(v2) + text('x<y'))}>{t('e14', v2)}</span><b title={t('e15', 'a')} data-x={t('e16', 'c&d')}>{t('e17', text('c&d') + text('b'))}</b>
