<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	import { t } from './h.js';

	let { a: v0 = 'fa', b: v1 } = $props();
	let v2 = $state(['o']);
	setContext('m', v1);
	let v3 = $state(['o']);
	t('s3', v0);
	let v4 = $state(v1);
	setContext('k', v0);
	t('s4', getContext('m'));
</script>

<u>{v4}</u>
