<script>
	import Dot from './Dot.svelte';
	import Box from './Box.svelte';
	import Marks from './Marks.svelte';
	let v = $state.raw(1);
	let w = $state.raw(1);
	const steps = [
		() => {},
		() => { v = null; w = 2; },
		() => { v = 2; w = 0; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<svg><Dot --a={v} /><g><Dot --b="1" />{#if w}<Dot --c={w} />{/if}</g><a><Dot --d={v} /></a><foreignObject><Box --e={v} p="e" /></foreignObject><Marks /><Dot /></svg><Box --f={v} p="f" />
