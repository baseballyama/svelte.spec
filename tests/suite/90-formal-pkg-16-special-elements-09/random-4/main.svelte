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

<svelte:element this={t}><svelte:element this={s} style:color={v} data-a={v} onping={act}></svelte:element></svelte:element><svelte:element this={s} in:fade|global bind:this={r0} class:on={w} onping={act}></svelte:element><svelte:element this={s} foo={w} bind:this={r1}><svelte:element this={s} foo={w} {@attach att} data-a={v} bind:this={r2}></svelte:element></svelte:element>
