<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	import Other from './Other.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw(null);
	let w = $state.raw(undefined);
	let xs = $state.raw(["lime", "navy"]);
	let D = $state.raw(null);
	let E = $state.raw(undefined);
	const steps = [
		() => {},
		() => { v = "lime"; w = undefined; xs = []; D = Mark; E = undefined; },
		() => { v = "lime"; w = "navy"; xs = ["navy", "red", "lime"]; D = Other; E = Dot; },
		() => { v = 0; w = ""; xs = []; D = Mark; E = Dot; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
{#if w}<D --c={w} --d={w} --e={w} />{#if w}<Mark --d={v} />{:else}<Mark --d="red" --e={w} /><Mark /><Mark --d="red" />{/if}<Box --d={v} --e={w} p={v}><Box --e={v} p={v}><Mark /><Mark --c={v} /><Mark /></Box></Box>{:else}<Mark --e={v} /><Mark --c="red" /><Mark --c="red" />{/if}<div><div style:--c={v}>{#each xs as n8 (n8)}<Box --c={n8} p={n8}><Mark /></Box>{#if v}<Mark /><Mark --c={w} --e={v} /><Mark --c={n8} --d="red" --e="1{w}" />{:else}<Mark --d={v} />{/if}{/each}<Box --c={w} --d="1{w}" p={w}><Box --c={w} --d={w} p={v}><Mark --d="1{w}" /><Mark --c="red" --d="1{w}" --e={v} /></Box><Box --d={w} --e={v} p={w}><Mark --d={w} /><Mark --d="red" --e="red" /></Box></Box></div></div>
