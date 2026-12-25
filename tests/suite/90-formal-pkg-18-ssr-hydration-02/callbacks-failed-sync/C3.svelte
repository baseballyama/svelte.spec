<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';

	onDestroy(() => {
		(t('A destroyed', undefined), fail('callback of A'));
	});
</script>

<b>{'A'}</b>
