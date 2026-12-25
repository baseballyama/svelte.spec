<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	import { t, text, push } from './h.js';

	let { a: v0 } = $props();
	let v1 = $state(['o']);
	setContext('k', getContext('k'));
	t('s2', v0);
	let v2 = $state(['o']);
	setContext('l', getContext('m'));
	t('s3', getContext('m'));
	let v3 = $state(getContext('k'));
	setContext('l', getContext('l'));
	t('s4', v0);
</script>

<u>{text((push(v1, v0), v0)) + text(getContext('l'))}</u><span title={getContext('m')} {...{ title: 's', lang: 'en' }}>{'b'}</span>
