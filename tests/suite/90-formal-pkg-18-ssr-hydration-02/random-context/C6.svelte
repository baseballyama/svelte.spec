<svelte:options runes />

<script>
	import { getContext, setContext } from 'svelte';
	import { text } from './h.js';

	let { a: v0, b: v1 = 'fb' } = $props();
	let v2 = $state(v0);
	setContext('m', ((v2 = v0), v0));
</script>

<u>{((v2 = text(v1) + text(v0)), text(v0) + text(v1))}</u><u>{getContext('k')}</u><i title={(v2 = v1)}>{((v2 = getContext('k')), text(v1) + text(v0))}</i>
