<script>
	import { fn, take } from './page.js';

	let s = $state.raw('div');
	let t = null;
	let v = $state.raw('red');
	let w = $state.raw(false);
	let act = fn('act');
	let att = $state.raw(fn('att1'));
	let fade = fn('fade');
	let r0 = $state.raw();
	let r1 = $state.raw();
	let r2 = $state.raw();
	let r3 = $state.raw();

	export function set(values) {
		if ('s' in values) s = values.s;
		if ('v' in values) v = values.v;
		if ('w' in values) w = values.w;
		if ('att' in values) att = values.att;
	}

	export const make = fn;

	export const list = (target) => take({ r0, r1, r2, r3 }, target);
</script>

{#if w}<section use:act foo={w} bind:this={r0}><svelte:element this={s} use:act={w} bind:this={r1}></svelte:element></section>{/if}<svelte:element this={t} class:on={w} use:act bind:this={r2}><svelte:element this={s} data-a={v} class={v} onping={act} style:color={v} use:act></svelte:element></svelte:element><section {@attach att} onping={act} bind:this={r3} data-a={v}><i>{v}</i></section>
