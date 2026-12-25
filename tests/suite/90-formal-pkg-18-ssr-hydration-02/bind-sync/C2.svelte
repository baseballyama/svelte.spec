<svelte:options runes />

<script>
	import { t } from './h.js';

	let { value: v0 = $bindable(t('fallback two', 'two')) } = $props();
</script>

<b>{v0}</b>
