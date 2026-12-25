<svelte:options runes />

<script>
	import { t } from './h.js';

	let { a: v0 = t('e10', 'fa') } = $props();
	let v1 = $state(v0);
	let v2 = $state('c&d');
</script>

<u>{t('e12', v1)}</u>
