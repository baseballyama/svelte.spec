<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts } from 'svelte';
	import { t, text } from './h.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';

	let v0 = $state(text(hasContext('m')) + text([...getAllContexts().keys()]));
	t('s1', getContext('m'));
</script>

{#if true}<C9 {...{ a: 's' }} b={getContext('k')} /><svelte:element this={'section'} title={getContext('l')}>{'x<y'}</svelte:element>{#each [] as v1}<u>{v0}</u><u>{getContext('l')}</u>{:else}{@const v1 = v0}<u>{text('x<y') + text(v0)}</u><span {...{ title: 's', lang: 'en' }} style:color={'red'}>{'b'}</span>{/each}{:else if (v0 = 'a')}<u>{'x<y'}</u>{:else if false}{@html '<s>h<\/s>'}<C10 a={v0} />{/if}{#if getContext('l')}<b class:on={false} style:color={'red'}>{'a'}</b><span title={v0} class:on={true}>{text(hasContext('l')) + text([...getAllContexts().keys()])}</span>{:else if false}{#key ((v0 = getContext('m')), text(v0) + text(v0))}<b data-x={(v0 = getContext('k'))} style:color={'red'}>{(v0 = getContext('k'))}</b><i title={getContext('l')}>{text(hasContext('m')) + text([...getAllContexts().keys()])}</i><u>{getContext('m')}</u>{/key}<u>{v0}</u>{:else if true}{@const v1 = v0}<i>{getContext('l')}</i>{#if false}{@const v2 = v0}<i title={getContext('k')} style:color={'blue'}>{v1}</i>{:else}<span title={getContext('l')}>{text((v0 = v0)) + text(text(hasContext('k')) + text([...getAllContexts().keys()]))}</span>{/if}{/if}
