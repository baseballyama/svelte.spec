<script>
	import { fn, take } from './page.js';

	let s = $state.raw('div');
	let t = $state.raw(null);
	let v = $state.raw('red');
	let w = $state.raw(false);
	let act = fn('act');
	let att = $state.raw(fn('att1'));
	let fade = fn('fade');
	let r0 = $state.raw();

	export function set(values) {
		if ('s' in values) s = values.s;
		if ('t' in values) t = values.t;
		if ('v' in values) v = values.v;
		if ('w' in values) w = values.w;
		if ('att' in values) att = values.att;
	}

	export const make = fn;

	export const list = (target) => take({ r0 }, target);
</script>

<i>{v}</i><svelte:element this={t} style:color={v}></svelte:element>{#if v}<svelte:element this={t} in:fade|global data-a={v} bind:this={r0}><b foo={w} data-a={v}></b><svelte:element this={s} class={v} class:on={w} use:act={w}></svelte:element></svelte:element>{/if}
