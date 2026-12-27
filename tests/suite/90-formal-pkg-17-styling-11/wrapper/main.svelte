<script>
	import Box from './Box.svelte';
	let v = $state.raw("red");
	let w = $state.raw(1);
	let xs = $state.raw([1, 2]);
	const steps = [
		() => {},
		() => { v = null; w = 2; xs = [2, 1, 3]; },
		() => { v = ""; w = null; xs = [3]; },
		() => { v = 0; w = ""; xs = []; },
		() => { v = false; w = undefined; xs = [1]; },
		() => { v = "a, b"; w = undefined; xs = [1]; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
t<Box --a={v} --B-c="x{w}" --lit="1px 2px" p={v}><i>{w}</i></Box><Box p={w} /><div><Box --z={w}><Box --y={v} /></Box></div>{#if v}<Box --only="1" />{/if}<Box --bare --empty="" />{#each xs as x (x)}<Box --x={x} />{/each}{#snippet s(q)}<Box --q={q} />{/snippet}{@render s(w)}
