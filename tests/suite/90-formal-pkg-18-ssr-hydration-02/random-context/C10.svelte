<svelte:options runes />

<script>
	import { hasContext, getAllContexts, setContext } from 'svelte';
	import { text, push } from './h.js';

	let { a: v0 = 'fa' } = $props();
	let v1 = $state(text(hasContext('l')) + text([...getAllContexts().keys()]));
	setContext('m', v0);
	let v2 = $state(['o']);
</script>

<span title={v1} {...{ title: 's', lang: 'en' }}>{(v1 = text(v0) + text(v1))}</span><u>{v1}</u><i title={'c&d'} style:color={'red'}>{(push(v2, text(v2) + text(v0)), text(v1) + text(v0))}</i>
