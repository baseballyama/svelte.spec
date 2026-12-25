<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';

	onDestroy(() => {
		(t('B destroyed', undefined), fail('callback of B'));
	});
</script>

<b>{'B'}</b>
