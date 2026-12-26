<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({fn: 'b', ret: {tag: 'b', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const c = build({fn: 'c', ret: {tag: 'c', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const f = build({fn: 'f'});
	const o = build({tag: 'o'});
	let x = $state.raw(build(1));
	let y = $state.raw(build({tag: 'y1'}));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { x = build(3); },
		() => { x = build(0); },
		() => { x = build(false); },
		() => { x = build(1); y = build({tag: 'y2'}); },
		() => { y = build({tag: 'y2'}); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a={ev(x ? f : 1)} use:b={ev(x ? o : null)} use:c={ev(y)}></p>{/if}
