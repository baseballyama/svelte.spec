<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { text } from './h.js';
	import C3 from './C3.svelte';

	let v0 = $state(getContext('m'));
	let v1 = $state(getContext('l'));
	setContext('l', text(hasContext('m')) + text([...getAllContexts().keys()]));
	let v2 = $state(getContext('k'));
	setContext('k', (v2 = v2));
</script>

<C3 {...{ a: 's' }} b={v0} /><b data-x={v0}>{text(v1) + text('b')}</b>
