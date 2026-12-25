<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text, push } from './h.js';

	let v0 = $state(getContext('l'));
	t('s1', text(v0) + text(v0));
	let v1 = $state('c&d');
	let v2 = $state(['o']);
	setContext('k', (push(v2, v0), v0));
</script>

{#await 'w'}{@const v3 = v0}{@html '<s>h<\/s>'}{#snippet s14(v4, v5)}<u>{'b'}</u>{/snippet}{@render s14(getContext('m'), (v1 = 'x<y'))}{#if text(v2) + text(text(v3) + text(v3))}<u>{getContext('k')}</u>{:else if false}<b data-x={((v0 = getContext('l')), getContext('l'))} class:on={false}>{v0}</b><u>{((v0 = text(v1) + text(v3)), ((v1 = v0), v3))}</u><u>{((v1 = text(v1) + text(v1)), 'x<y')}</u>{:else}<span {...{ title: 's', lang: 'en' }}>{(push(v2, text(v1) + text(v1)), getContext('m'))}</span><span {...{ title: 's', lang: 'en' }} class:on={true}>{'b'}</span><i data-x={text(hasContext('m')) + text([...getAllContexts().keys()])} style:color={'blue'}>{((v1 = v1), v3)}</i>{/if}{:then v3}{@const v4 = text('c&d') + text(getContext('k'))}{#if text(v0) + text(getContext('k'))}{@const v5 = text(hasContext('m')) + text([...getAllContexts().keys()])}<u>{getContext('k')}</u><b>{((v1 = ((v0 = v4), v5)), 'a')}</b><span class:on={getContext('k')} style:color={'blue'}>{((v0 = (push(v2, v1), v4)), 'a')}</span>{/if}<svelte:element this={'section'} title={v1} data-x={(v0 = v3)} class:on={false}>{(push(v2, (push(v2, v4), v3)), text(hasContext('k')) + text([...getAllContexts().keys()]))}</svelte:element>{/await}
