<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';

	onDestroy(() => {
		fail('first');
	});
	onDestroy(() => {
		t('after first', undefined);
	});
</script>


