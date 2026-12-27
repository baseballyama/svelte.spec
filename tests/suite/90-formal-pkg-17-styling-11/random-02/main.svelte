<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	import Other from './Other.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw("lime");
	let w = $state.raw(null);
	let xs = $state.raw([]);
	let D = $state.raw(null);
	let E = $state.raw(Dot);
	const steps = [
		() => {},
		() => { v = undefined; w = null; xs = []; D = null; E = Dot; },
		() => { v = null; w = 0; xs = ["red"]; D = null; E = Dot; },
		() => { v = "lime"; w = ""; xs = []; D = Other; E = undefined; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Mark --c="red" /><div><Mark /><D />{#if v}<svg>{#if v}<Dot --d={v} --e="1{w}" /><Dot --c={w} --d="red" />{:else}<Dot --c="red" --d={w} /><Dot --c={v} --d="1{w}" /><Dot --d={v} --e={v} />{/if}</svg><Box --c={w} --e="red" p={w}><svg><Dot --d={v} /><Dot --e="1{w}" /></svg></Box>{:else}<Mark --c="red" --e="1{w}" /><Mark />{/if}</div>
