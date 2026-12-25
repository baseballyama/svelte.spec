<svelte:options runes />

<script>
	import { t } from './h.js';
	import C7 from './C7.svelte';

	let v0 = $state(undefined);
	let v1 = $state(undefined);
	let v2 = $state(undefined);
</script>

<C7 bind:a={v1} />{@html t('e8', '<s>h<\/s>')}
