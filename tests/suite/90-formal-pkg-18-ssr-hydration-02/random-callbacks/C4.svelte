<svelte:options runes />

<script>
	import { t } from './h.js';
	import C5 from './C5.svelte';

	let { a: v0, b: v1 = t('e2', 'fb') } = $props();
	let v2 = $state(v0);
</script>

<C5 {...t('e4', { a: 's' })} b={t('e5', v2)} />
