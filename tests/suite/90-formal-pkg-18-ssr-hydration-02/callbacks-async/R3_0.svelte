<svelte:options runes />

<script>
	import { getContext, onDestroy } from 'svelte';
	import { t } from './h.js';

	onDestroy(() => {
		getContext('k');
	});
	onDestroy(() => {
		t('last', undefined);
	});
</script>

{getContext('k')}
