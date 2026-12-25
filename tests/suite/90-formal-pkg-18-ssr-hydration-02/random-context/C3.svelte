<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text, push } from './h.js';
	import C4 from './C4.svelte';

	let { a: v0 = 'fa', b: v1 = 'fb' } = $props();
	let v2 = $state(['o']);
	t('s1', text(v2) + text(v0));
	let v3 = $state(v0);
	setContext('m', (v3 = v0));
	t('s2', getContext('l'));
</script>

<C4 {...{ a: 's' }} />{#key 'a'}<u>{text(v2) + text((push(v2, v3), v0))}</u><span data-x={text(text(v2) + text(v3)) + text(v1)}>{(push(v2, text(hasContext('m')) + text([...getAllContexts().keys()])), text(hasContext('k')) + text([...getAllContexts().keys()]))}</span>{/key}{#if false}<span title={getContext('m')} {...{ title: 's', lang: 'en' }} style:color={'red'}>{'b'}</span><span {...{ title: 's', lang: 'en' }} data-x={text(v2) + text(text(v2) + text(v0))} class:on={false}>{(v3 = 'c&d')}</span>{/if}
