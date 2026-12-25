<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text } from './h.js';

	let v0 = $state('x<y');
	setContext('l', getContext('m'));
	t('s1', text(v0) + text(v0));
</script>

{#snippet s11(v1, v2)}{@const v3 = v1}{#snippet s12(v4, v5)}<u>{'c&d'}</u><span title={v0}>{((v0 = (v0 = v2)), (v0 = v3))}</span>{/snippet}{@render s12(v1, (v0 = 'b'))}{#snippet s13(v4, v5)}<i title={v4} {...{ title: 's', lang: 'en' }} class:on={false}>{text(getContext('l')) + text(v2)}</i><u>{'x<y'}</u>{/snippet}{@render s13('b', 'a')}<u>{getContext('k')}</u>{/snippet}{@render s11(text(((v0 = v0), v0)) + text(((v0 = v0), v0)), text(text(v0) + text(v0)) + text(text(hasContext('l')) + text([...getAllContexts().keys()])))}
