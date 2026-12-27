<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	import Other from './Other.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw("red");
	let w = $state.raw(false);
	let xs = $state.raw(["lime", "navy"]);
	let D = $state.raw(Mark);
	let E = $state.raw(undefined);
	const steps = [
		() => {},
		() => { v = ""; w = false; xs = ["lime", "navy"]; D = Other; E = undefined; },
		() => { v = "lime"; w = "red"; xs = []; D = Mark; E = undefined; },
		() => { v = undefined; w = 0; xs = ["red"]; D = Other; E = Dot; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<div><Box --c="1{w}" --d={w} --e="red" p={w}><Box --c={v} --d="red" --e="red" p={w}><Mark --c={w} /></Box></Box></div><svg>{#if v}{#each xs as n6 (n6)}<Dot --c="1{w}" /><Dot />{/each}{:else}<Dot --c={w} --e={w} /><Dot --d={v} --e={v} /><Dot --e={w} />{/if}</svg><div><Box --e="1{w}" p={w}><Mark --d="1{w}" /><Mark --c={v} />{#each xs as n10 (n10)}{#if v}<Mark /><Mark --c={n10} --d={n10} /><Mark --d={v} />{:else}<Mark --c={w} /><Mark --e="1{w}" />{/if}<Box --c={w} p={v}><Mark --d={n10} /></Box><div><Mark /></div>{/each}</Box><D /></div>
