<svelte:options runes />

<script>
	import { t, text, push } from './h.js';

	let { a: v0, b: v1 } = $props();
	let v2 = $state(v1);
	let v3 = $state(((v2 = text(v2) + text(v2)), text(v2) + text(v0)));
	let v4 = $state(['o']);
</script>

<svelte:boundary><u>{t('e12', v0)}</u></svelte:boundary>{#if t('e13', true)}<u>{t('e14', (v2 = ((v2 = v0), v3)))}</u><span title={t('e15', 'c&d')} {...t('e16', { title: 's', lang: 'en' })} data-x={t('e17', text(v2) + text((push(v4, v2), v2)))}>{t('e18', (v2 = (v3 = v0)))}</span>{:else if t('e19', false)}<span title={t('e20', v2)}>{t('e21', (push(v4, 'b'), ((v3 = v0), v2)))}</span><i class:on={t('e22', text(((v3 = v2), v1)) + text(text(v4) + text(v2)))}>{t('e23', text('x<y') + text((push(v4, v2), v1)))}</i><b data-x={t('e24', ((v3 = (push(v4, v3), v3)), (push(v4, v2), v1)))}>{t('e25', (v2 = ((v2 = v3), v2)))}</b>{:else}{@const v5 = t('e26', ((v3 = v1), text(v0) + text(v0)))}<u>{t('e27', ((v2 = v3), ((v2 = v2), v0)))}</u><u>{t('e28', v2)}</u><i {...t('e29', { title: 's', lang: 'en' })} class:on={t('e30', false)}>{t('e31', text('a') + text((push(v4, v3), v1)))}</i>{/if}
