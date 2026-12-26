<svelte:options runes={true} />
<script>
	import { build, ev, handled, out } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({fn: 'b', ret: {tag: 'b', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	let shown = $state(true);
	const ops = [
		() => { shown = false; },
		() => { },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:a use:b out:out={100}></p>{/if}
