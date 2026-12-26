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

	export function set(values) {
		if ('s' in values) s = values.s;
		if ('t' in values) t = values.t;
		if ('v' in values) v = values.v;
		if ('w' in values) w = values.w;
		if ('att' in values) att = values.att;
	}

	export const make = fn;

	export const list = (target) => take({ r0, r1 }, target);
</script>

<svelte:element this={s} bind:this={r0} class={v} {@attach att} class:on={w}><section data-a={v} in:fade|global onping={act} foo={w} class={v} use:act={w}><b in:fade|global class={v} data-a={v} class:on={w}></b></section></svelte:element><svelte:element this={s} style:color={v} data-a={v} onping={act}></svelte:element><svelte:element this={s} {@attach att} use:act bind:this={r1} in:fade|global><svelte:element this={t}><section in:fade|global onping={act} data-a={v} use:act={v} {@attach att}></section></svelte:element></svelte:element>
