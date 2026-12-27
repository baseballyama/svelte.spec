<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw("");
	let w = $state.raw("");
	let xs = $state.raw(["navy", "red", "lime"]);
	let D = $state.raw(null);
	let E = $state.raw(undefined);
	const steps = [
		() => {},
		() => { v = ""; w = ""; xs = ["red"]; D = Mark; E = undefined; },
		() => { v = 0; w = false; xs = ["lime", "navy"]; D = Mark; E = Dot; },
		() => { v = 0; w = false; xs = ["red"]; D = null; E = Dot; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Box --d={v} p={v}><D --c="1{w}" --d="1{w}" --e={v} /><Box --e={v} p={v}><D --c={w} /></Box></Box><Mark --c="1{w}" /><div>{#each xs as n6 (n6)}<div><D --e={v} /><svg><Dot --c={n6} --d={w} /></svg><div style:--c={w}><Mark --d="red" /></div></div><Mark --c={v} />{/each}</div>
