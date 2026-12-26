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
	let r1 = $state.raw();
	let r2 = $state.raw();

	export function set(values) {
		if ('s' in values) s = values.s;
		if ('t' in values) t = values.t;
		if ('v' in values) v = values.v;
		if ('w' in values) w = values.w;
		if ('att' in values) att = values.att;
	}

	export const make = fn;

	export const list = (target) => take({ r0, r1, r2 }, target);
</script>

<svelte:element this={t} in:fade|global class={v} use:act bind:this={r0} {@attach att} data-a={v} class:on={w}><svelte:element this={s} bind:this={r1} use:act onping={act} data-a={v}>{#if v}{/if}</svelte:element></svelte:element><svelte:element this={s} bind:this={r2} style:color={v} use:act={w}></svelte:element><i>{v}</i>
