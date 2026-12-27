<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	let v = $state.raw("red");
	let w = $state.raw("lime");
	const steps = [
		() => {},
		() => { v = "red"; w = null; },
		() => { v = ""; w = "lime"; },
		() => { v = "navy"; w = undefined; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Mark /><Box --c={v}><Mark /><Box p="x"><u style="--c: green"><Mark /></u></Box><Box --c={w} --e="1"><Mark /></Box></Box><div style:--c={w}><Mark /><Box --e={v}><Mark /></Box></div>
