<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	import { t } from './h.js';

	let { a: v0 } = $props();
	let v1 = $state(v0);
	setContext('m', (v1 = v1));
	t('s3', v1);
</script>

<u>{getContext('l')}</u><span {...{ title: 's', lang: 'en' }} style:color={'red'}>{'b'}</span><span>{'a'}</span>
