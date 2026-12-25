<svelte:options runes css="injected" />

<script>
	import { text } from './h.js';

	let v0 = $state(text(text('a') + text('x<y')) + text('c&d'));
</script>

<svelte:head>{#key v0}<meta name={v0} /><meta name={text(v0) + text('c&d')} />{/key}{#each ['p'] as v1}<meta name={text('b') + text(v0)} />{:else}<meta name={'a'} /><meta name={text(v0) + text(text(v0) + text(v0))} /><meta name={text(v0) + text(text(v0) + text(v0))} />{/each}</svelte:head><svelte:element this={undefined} class:on={false} style:color={'blue'}>{'a'}</svelte:element>{@html '<s>h<\/s>'}

<style>
	:global(p) {
		--c1: 1;
	}
</style>
