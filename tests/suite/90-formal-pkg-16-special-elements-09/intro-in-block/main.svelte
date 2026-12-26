<script>
	import { fn, take } from './page.js';

	let tag = $state.raw('div');
	let a = $state.raw(true);
	let b = $state.raw(true);
	let act = fn('act');
	let top = fn('top');
	let local = fn('local');
	let global = fn('global');
	let deep = fn('deep');
	let deepRegular = fn('deepRegular');

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('a' in values) a = values.a;
		if ('b' in values) b = values.b;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} in:top></svelte:element>{#if a}<svelte:element this={tag} in:local use:act></svelte:element><svelte:element this={tag} in:global|global></svelte:element>{#if b}<svelte:element this={tag} in:deep></svelte:element><p in:deepRegular></p>{/if}{/if}
