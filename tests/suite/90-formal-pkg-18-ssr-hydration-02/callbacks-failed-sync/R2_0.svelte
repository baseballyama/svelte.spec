<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';

	onDestroy(() => {
		(t('root destroyed', undefined), fail('callback'));
	});
</script>

<svelte:head>{fail('head')}</svelte:head>{'x'}
