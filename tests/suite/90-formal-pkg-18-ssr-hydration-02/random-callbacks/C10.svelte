<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, text, fail } from './h.js';
	import C11 from './C11.svelte';

	let { a: v0 } = $props();
	let v1 = $state(v0);
	onDestroy(() => {
		(t('d5', undefined), fail(text('d5 ') + text(t('d5', v0))));
	});
</script>

<C11 {...t('e51', { a: 's' })} />{#key t('e57', 'b')}<i {...t('e58', { title: 's', lang: 'en' })} class:on={t('e59', true)}>{t('e60', text('x<y') + text('c&d'))}</i><u>{t('e61', 'b')}</u>{/key}
