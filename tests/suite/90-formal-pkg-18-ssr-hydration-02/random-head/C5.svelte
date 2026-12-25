<svelte:options runes />

<script>
	import { text } from './h.js';

	let { a: v0, b: v1 = 'fb' } = $props();
	let v2 = $state(text('x<y') + text(text(v1) + text(v0)));
	let v3 = $state(text(v1) + text('c&d'));
</script>

<svelte:head><meta name={v1} /><title>{v3}</title></svelte:head><b title={'b'} {...{ title: 's', lang: 'en' }} class:on={true}>{text('b') + text('c&d')}</b><u>{v0}</u><b title={'x<y'}>{text(text(v3) + text(v3)) + text(v1)}</b>
