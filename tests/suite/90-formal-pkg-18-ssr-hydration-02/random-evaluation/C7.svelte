<svelte:options runes />

<script>
	import { t, text, push } from './h.js';

	let { a: v0 } = $props();
	let v1 = $state(v0);
	let v2 = $state(['o']);
	let v3 = $state(v1);
</script>

<u>{t('e4', text(v2) + text((push(v2, v0), v0)))}</u><u>{t('e5', 'x<y')}</u><i class:on={t('e6', text(v0) + text(((v1 = v0), v3)))}>{t('e7', text(text(v2) + text(v0)) + text((push(v2, v0), v3)))}</i>
