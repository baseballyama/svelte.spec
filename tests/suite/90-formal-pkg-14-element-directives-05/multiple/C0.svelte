<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const o = build({tag: 'o', m: {fn: 'm', ret: {tag: 'm', update: {fn: 'update'}, destroy: {fn: 'destroy'}}}});
	let x = $state.raw(build(1));
	let y = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { y = build(2); },
		() => { x = build(3); y = build(3); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a={ev(x)} use:a={ev(y)} use:a use:a={ev(x)} use:o.m={ev(y)} use:o.m></p>{/if}
