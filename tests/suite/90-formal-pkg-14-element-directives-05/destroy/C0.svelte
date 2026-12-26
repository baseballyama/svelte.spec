<svelte:options runes={true} />
<script>
	import { build, ev, handled, out } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({fn: 'b', ret: {tag: 'b', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { shown = false; },
		() => { },
		() => { },
		() => { },
		() => { shown = false; },
		() => { },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a={ev(x)} use:b out:out={300}><i out:out={100}></i><i out:out={200}></i></p>{/if}
