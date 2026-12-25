<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text, push } from './h.js';
	import C8 from './C8.svelte';

	let v0 = $state(getContext('k'));
	setContext('k', getContext('l'));
	t('s1', 'x<y');
	let v1 = $state(getContext('l'));
	setContext('m', v1);
	t('s2', ((v1 = v0), v1));
	let v2 = $state(['o']);
</script>

{#if (v0 = getContext('l'))}{@html '<s>h<\/s>'}<u>{text((v0 = v0)) + text(text(v2) + text(v1))}</u>{#if text(v2) + text(getContext('k'))}{@const v3 = 'x<y'}<b title={(v0 = getContext('m'))}>{((v1 = 'b'), v1)}</b>{/if}{:else if false}{#each ['p', 'q'] as v3}<u>{text(v0) + text(text(v1) + text(v0))}</u><u>{v3}</u>{/each}{:else}{#snippet s7(v3, v4)}<span title={'b'} {...{ title: 's', lang: 'en' }} style:color={'blue'}>{v1}</span><u>{(v0 = ((v0 = v0), v1))}</u><b title={getContext('m')}>{v3}</b>{/snippet}{@render s7(v0, text(v1) + text(v1))}{@html '<s>h<\/s>'}{/if}{@html '<s>h<\/s>'}{#await 'w'}{@const v3 = text(hasContext('m')) + text([...getAllContexts().keys()])}<svelte:element this={'em'} data-x={text(hasContext('l')) + text([...getAllContexts().keys()])} class:on={v3}>{(v0 = v3)}</svelte:element>{:then v3}{@const v4 = 'b'}<u>{v1}</u><C8 {...{ a: 's' }} b={'c&d'} />{#key v4}<b class:on={true}>{v4}</b><i data-x={(push(v2, text(v2) + text(v1)), getContext('m'))} class:on={true} style:color={'red'}>{((v0 = v1), text(hasContext('l')) + text([...getAllContexts().keys()]))}</i>{/key}{/await}
