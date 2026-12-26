<script>
	import { fn, take } from './page.js';

	let tag = $state.raw(null);
	let yes = $state.raw(true);
	let local = fn('local');
	let global = fn('global');
	let inLocal = fn('inLocal');
	let inBlock = fn('inBlock');
	let inGlobal = fn('inGlobal');
	let ifLocal = fn('ifLocal');
	let ifInLocal = fn('ifInLocal');
	let ifInBlock = fn('ifInBlock');
	let ifInGlobal = fn('ifInGlobal');

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('yes' in values) yes = values.yes;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} in:local><b in:inLocal></b>{#if yes}<i in:inBlock></i><u in:inGlobal|global></u>{/if}</svelte:element><svelte:element this={tag} in:global|global></svelte:element>{#if tag}<p in:ifLocal><b in:ifInLocal></b>{#if yes}<i in:ifInBlock></i><u in:ifInGlobal|global></u>{/if}</p>{/if}
