<script>
	import Box from './Box.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw("\"><script>");
	let w = $state.raw("&quot;' onload=\"x\"");
	let u = $state.raw(null);
	const steps = [
		() => {}
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Box --z={v} --a={w} --m='"&amp;<' --n={u} --t="x{v}y" /><svg><Dot --k={v} --j={w} /></svg><Box --none={u} /><svg><Dot --none={u} /></svg>
