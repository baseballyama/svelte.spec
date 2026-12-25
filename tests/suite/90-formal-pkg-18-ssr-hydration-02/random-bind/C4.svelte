<svelte:options runes />

<script>
	import { t } from './h.js';

	let { a: v0 = $bindable(t('e40', 'fa')) } = $props();
	let v1 = $state(undefined);
</script>

{@html t('e41', '<s>h<\/s>')}
