<svelte:options runes />

<script>
	import { t, text, push } from './h.js';
	import C2 from './C2.svelte';

	let v0 = $state('-');
	let v1 = $state(['o']);
</script>

{v0}<b title={t('a', (v0 = text(v0) + text('a')))} {...t('spread', { lang: 'en' })} data-x={t('b', (v0 = text(v0) + text('b')))}>{t('c', (v0 = text(v0) + text('c')))}</b><i><u class:on={t('class', '1')}></u><u style:color={t('style', 'red')}></u></i>{@html t('html', '<s>h<\/s>')}<svelte:element this={t('this', 'em')} title={t('d', (v0 = text(v0) + text('d')))}>{t('e', (v0 = text(v0) + text('e')))}</svelte:element><svelte:element this={t('no this', undefined)} title={t('never', undefined)}>{t('never', undefined)}</svelte:element>{#if t('if 1', undefined)}{t('never', undefined)}{:else if t('if 2', 'y')}{t('f', (v0 = text(v0) + text('f')))}{:else if t('never', 'y')}{t('never', undefined)}{:else}{t('never', undefined)}{/if}{#if t('if 3', undefined)}{t('never', undefined)}{:else}{t('g', (v0 = text(v0) + text('g')))}{/if}{#each t('each', ['p', 'q']) as v2}{@const v3 = t('const', text(v2) + text('c'))}{v3}{v3}{t('item', v2)}{:else}{t('never', undefined)}{/each}{#each t('empty', []) as v2}{t('never', undefined)}{:else}{t('h', (v0 = text(v0) + text('h')))}{/each}{#await t('await', new Promise(() => {}))}{t('pending', undefined)}{:then v2}{t('never', undefined)}{/await}{#await t('value', 'w')}{t('never', undefined)}{:then v2}{v2}{v2}{/await}{#snippet s1(v2, v3)}{v2}{v2}{v3}{v2}{/snippet}{@render s1(t('i', (v0 = text(v0) + text('i'))), t('j', (v0 = text(v0) + text('j'))))}<C2 a={t('k', (v0 = text(v0) + text('k')))} {...t('props', { b: 'B' })} />{(push(v1, 'late'), undefined)}{v1}{v0}
