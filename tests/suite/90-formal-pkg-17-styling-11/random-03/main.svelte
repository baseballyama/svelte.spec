<script>
	import Box from './Box.svelte';
	import Mark from './Mark.svelte';
	import Dot from './Dot.svelte';
	let v = $state.raw("");
	let w = $state.raw(false);
	let xs = $state.raw(["navy", "red", "lime"]);
	let D = $state.raw(null);
	let E = $state.raw(undefined);
	const steps = [
		() => {},
		() => { v = "navy"; w = "red"; xs = []; D = null; E = undefined; },
		() => { v = "lime"; w = ""; xs = ["lime", "navy"]; D = null; E = Dot; },
		() => { v = "navy"; w = "navy"; xs = ["red"]; D = null; E = undefined; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
{#each xs as n1 (n1)}{#each xs as n2 (n2)}<Mark --d={w} />{/each}{#each xs as n4 (n4)}<Mark --e="1{w}" />{/each}{/each}{#if v}{#if v}<Box --c={w} --d={w} --e={w} p={v}><Mark --c="red" --e="red" /><Mark /></Box>{:else}<Mark /><Mark />{/if}{:else}<Mark /><Mark --d="red" /><Mark --c="red" />{/if}<div>{#each xs as n9 (n9)}{#each xs as n10 (n10)}<Box --e="red" p={n9}><Mark /></Box><Mark />{/each}<Mark --e="red" /><Mark --d="red" --e="1{w}" />{/each}</div>
