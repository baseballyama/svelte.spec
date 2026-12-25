<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	import { t } from './h.js';
	import C6 from './C6.svelte';

	let v0 = $state('x<y');
	setContext('k', (v0 = v0));
	t('s1', 'a');
</script>

{#snippet s5(v1, v2)}<C6 a={v0} {...{ b: 's' }} />{#await new Promise(() => {})}<i class:on={false} style:color={'red'}>{'c&d'}</i><span title={getContext('m')} class:on={false}>{(v0 = (v0 = v1))}</span>{:then v3}<span {...{ title: 's', lang: 'en' }} data-x={getContext('m')} style:color={'blue'}>{getContext('l')}</span><u>{v3}</u><span {...{ title: 's', lang: 'en' }} class:on={true} style:color={'blue'}>{getContext('l')}</span>{/await}{/snippet}{@render s5(v0, v0)}
