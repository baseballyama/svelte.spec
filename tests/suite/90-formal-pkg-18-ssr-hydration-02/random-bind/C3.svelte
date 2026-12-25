<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = $bindable(t('e1', 'fa')) } = $props();
	let v1 = $state(v0);
	let v2 = $state(text('c&d') + text(text(v1) + text(v0)));
	let v3 = $state(text(v1) + text('a'));
</script>

{#if t('e2', false)}{@const v4 = t('e3', v3)}<span>{t('e4', 'c&d')}</span><i title={t('e5', v4)} {...t('e6', { title: 's', lang: 'en' })} style:color={t('e7', 'red')}>{t('e8', v3)}</i>{:else if t('e9', false)}{@const v4 = t('e10', v3)}<u>{t('e11', 'a')}</u><b title={t('e12', v1)} style:color={t('e13', 'red')}>{t('e14', text('b') + text(v4))}</b>{:else if t('e15', false)}{@const v4 = t('e16', text(v2) + text(v3))}<u>{t('e17', v2)}</u>{/if}{#each t('e18', []) as v4}<i class:on={t('e19', false)}>{t('e20', v4)}</i><u>{t('e21', 'a')}</u>{:else}<u>{t('e22', v0)}</u>{/each}
