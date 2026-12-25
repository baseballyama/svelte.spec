<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = $bindable() } = $props();
	let v1 = $state(text(text(v0) + text(v0)) + text('b'));
</script>

{#each t('e1', ['p', 'q']) as v2}<b title={t('e2', text('b') + text(v1))} class:on={t('e3', true)} style:color={t('e4', 'red')}>{t('e5', text(v1) + text(v0))}</b><u>{t('e6', v2)}</u>{:else}<b>{t('e7', v1)}</b>{/each}
