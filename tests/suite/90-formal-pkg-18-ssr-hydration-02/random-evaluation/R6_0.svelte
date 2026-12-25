<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';

	let v0 = $state('c&d');
	let v1 = $state(v0);
</script>

<svelte:boundary><i title={t('e1', text('c&d') + text(text(v1) + text(v1)))} {...t('e2', { title: 's', lang: 'en' })}>{t('e3', v1)}</i><b>{t('e4', (v0 = ((v1 = v0), v0)))}</b>{#snippet failed(v2)}<svelte:element this={t('e5', undefined)} data-x={t('e6', 'c&d')} class:on={t('e7', true)}>{t('e8', v2)}</svelte:element><svelte:boundary><u>{t('e9', fail(v1))}</u><span>{t('e10', ((v1 = ((v0 = v2), v0)), text(v1) + text(v2)))}</span>{#snippet failed(v3)}{@const v4 = t('e11', v3)}<i title={t('e12', v2)} data-x={t('e13', (v1 = v3))}>{t('e14', ((v1 = text(v3) + text(v4)), (v1 = v0)))}</i><u>{t('e15', (v1 = v1))}</u>{/snippet}</svelte:boundary>{/snippet}</svelte:boundary>
