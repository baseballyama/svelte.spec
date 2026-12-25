<svelte:options runes />

<script>
	import { t } from './h.js';

	let { a: v0 } = $props();
	let v1 = $state(['o']);
	let v2 = $state('c&d');
</script>

<b>{t('e22', (v2 = 'b'))}</b><u>{t('e23', 'c&d')}</u><u>{t('e24', v2)}</u>
