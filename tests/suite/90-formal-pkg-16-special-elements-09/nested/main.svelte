<script>
	import { fn, take } from './page.js';

	let outer = $state.raw('div');
	let inner = $state.raw('span');
	let act = fn('act');
	let att = fn('att');
	let a = $state.raw();
	let b = $state.raw();
	let c = $state.raw();
	let d = $state.raw();

	export function set(values) {
		if ('outer' in values) outer = values.outer;
		if ('inner' in values) inner = values.inner;
	}

	export const list = (target) => take({ a, b, c, d }, target);
</script>

<svelte:element this={outer} bind:this={a} use:act>t<svelte:element this={inner} bind:this={b} {@attach att}><b bind:this={c} use:act></b></svelte:element></svelte:element><p bind:this={d}></p>
