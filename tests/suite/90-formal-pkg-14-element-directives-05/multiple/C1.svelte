<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const o = build({tag: 'o', m: {fn: 'm', ret: {tag: 'm', update: {fn: 'update'}, destroy: {fn: 'destroy'}}}});
	const n = build(null);
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a|b={ev(x)} use:o.m|a|once|o.m={ev(x)} use:a| use:a|global|local use:n?.b|a></p>{/if}
