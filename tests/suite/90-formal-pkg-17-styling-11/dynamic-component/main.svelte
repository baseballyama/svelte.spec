<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import Mark from './Mark.svelte';
	import Dot from './Dot.svelte';
	let C = $state.raw(A);
	let D = $state.raw(A);
	let E = $state.raw(Dot);
	let v = $state.raw("red");
	let w = $state.raw("lime");
	const steps = [
		() => {},
		() => { C = B; D = B; E = null; v = "red"; w = "lime"; },
		() => { C = undefined; D = null; E = Dot; v = "green"; w = null; },
		() => { C = A; D = B; E = Dot; v = "green"; w = "red"; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<div><D --c={v} p={v}><Mark /></D></div><svelte:component this={C} --c={w} p="s" /><svg><E --c="1" /></svg>
