<script>
	import { item, log, show } from './log.js';
	item('Child.svelte', 'instance', 0);
	let deep = $state({ x: 0, in: { y: 0 } });
	item('Child.svelte', 'instance', 1);
	let raw = $state.raw({ x: 0 });
	item('Child.svelte', 'instance', 2);
	const fixed = $state({ x: 0 });
	item('Child.svelte', 'instance', 3);
	const flat = $state.raw(0);
	item('Child.svelte', 'instance', 4);
	const sum = $derived(deep.x + deep.in.y);
	item('Child.svelte', 'instance', 5);
	export function set(v) { deep = v; }
	item('Child.svelte', 'instance', 6);
	export function get() { return deep; }
	item('Child.svelte', 'instance', 7);
	export function isDeep(v) { return deep === v; }
	item('Child.svelte', 'instance', 8);
	export function isRaw(v) { return raw === v; }
	item('Child.svelte', 'instance', 9);
	export { deep as 'the-state', deep as state, raw, sum, fixed, flat as 'flat state', flat };
</script>

<p>{show('Child.svelte', 0, deep.x)}</p>
<p>{show('Child.svelte', 1, deep.in.y)}</p>
<p>{show('Child.svelte', 2, raw.x)}</p>
<p>{show('Child.svelte', 3, sum)}</p>
<p>{show('Child.svelte', 4, fixed.x)}</p>
<p>{show('Child.svelte', 5, flat)}</p>
