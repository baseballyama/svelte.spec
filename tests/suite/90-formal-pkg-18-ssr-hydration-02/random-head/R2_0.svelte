<svelte:options runes />

<script>
	import { text } from './h.js';

	let v0 = $state(text('x<y') + text('a'));
	let v1 = $state(v0);
</script>

{#snippet s6(v2, v3)}{#await 'w'}<span {...{ title: 's', lang: 'en' }}>{v2}</span>{:then v4}<i>{text(v4) + text('x<y')}</i><i>{'a'}</i>{/await}<i title={v3} class:on={false}>{v3}</i>{@html '<s>h<\/s>'}{/snippet}{@render s6(text(text(v0) + text(v1)) + text(v0), v1)}{@html '<s>h<\/s>'}
