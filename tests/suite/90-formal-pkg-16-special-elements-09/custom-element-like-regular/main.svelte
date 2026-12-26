<script>
	import { fn, take } from './page.js';

	let t0 = 'pkg-16-09-props';
	let t1 = 'pkg-16-09-plain';
	let v = $state.raw('x');
	let c = $state.raw('red');
	let h = fn('h');
	let act = fn('act');
	let one0 = $state.raw();
	let two0 = $state.raw();
	let one1 = $state.raw();
	let two1 = $state.raw();

	export function set(values) {
		if ('v' in values) v = values.v;
		if ('c' in values) c = values.c;
	}

	export const list = (target) => take({ one0, two0, one1, two1 }, target);
</script>

<svelte:element this={t0} foo={v} bar="text" baz={v} count="n{v}" class={c} class:on={c} onping={h} use:act={v} bind:this={one0}>{v}</svelte:element><pkg-16-09-props foo={v} bar="text" baz={v} count="n{v}" class={c} class:on={c} onping={h} use:act={v} bind:this={two0}>{v}</pkg-16-09-props><svelte:element this={t1} foo={v} bar="text" baz={v} count="n{v}" class={c} class:on={c} onping={h} use:act={v} bind:this={one1}>{v}</svelte:element><pkg-16-09-plain foo={v} bar="text" baz={v} count="n{v}" class={c} class:on={c} onping={h} use:act={v} bind:this={two1}>{v}</pkg-16-09-plain>
