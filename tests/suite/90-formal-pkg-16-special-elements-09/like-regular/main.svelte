<script>
	import { fn, take } from './page.js';

	let tag = $state.raw('section');
	let a = $state.raw('a1');
	let c = $state.raw('red');
	let s = $state.raw('width: 1px');
	let p = $state.raw('p1');
	let act = fn('act');
	let other = fn('other');
	let att = $state.raw(fn('att1'));
	let h = $state.raw(fn('h1'));
	let one = $state.raw();
	let two = $state.raw();

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('a' in values) a = values.a;
		if ('c' in values) c = values.c;
		if ('s' in values) s = values.s;
		if ('p' in values) p = values.p;
		if ('att' in values) att = values.att;
		if ('h' in values) h = values.h;
	}

	export const make = fn;

	export const list = (target) => take({ one, two }, target);
</script>

<svelte:element this={tag} data-a={a} use:act={p} class="k {c}" title="text" class:on={c} {@attach att} data-b="&lt;{a}&gt;" style={s} style:color={c} onping={h} use:other style:--v="v{a}" bind:this={one}>{a}</svelte:element><section data-a={a} use:act={p} class="k {c}" title="text" class:on={c} {@attach att} data-b="&lt;{a}&gt;" style={s} style:color={c} onping={h} use:other style:--v="v{a}" bind:this={two}>{a}</section>
