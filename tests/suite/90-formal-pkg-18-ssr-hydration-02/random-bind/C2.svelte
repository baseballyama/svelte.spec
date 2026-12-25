<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = $bindable(t('e15', 'fa')), b: v1 = $bindable() } = $props();
	let v2 = $state(v0);
	let v3 = $state(undefined);
</script>

<span {...t('e16', { title: 's', lang: 'en' })} data-x={t('e17', text(text(v2) + text(v1)) + text(v0))}>{t('e18', v0)}</span>
