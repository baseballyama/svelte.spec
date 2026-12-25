<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = t('e1', 'fa') } = $props();
	let v1 = $state(v0);
	let v2 = $state((v1 = text(v1) + text(v1)));
	let v3 = $state((v1 = v2));
</script>

{#each t('e3', ['p']) as v4}<u>{t('e4', v3)}</u>{/each}
