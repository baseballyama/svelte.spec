<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';

	onDestroy(() => {
		t('failing destroyed', undefined);
	});
	fail('script');
	onDestroy(() => {
		t('never', undefined);
	});
</script>


