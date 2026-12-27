<script>
	import Num from './Num.svelte';
	import Num2 from './Num2.svelte';
	import Option from './Option.svelte';
	import { mathStyle } from './math.js';
	let v = $state.raw(1);
	let xs = $state.raw([1, 2]);
	$effect.pre(mathStyle);
	const steps = [
		() => {},
		() => { v = null; xs = [2, 1]; },
		() => { v = "x"; xs = []; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<math><Num --a={v} /><mrow><Num --b="1" --c={v} />{#if v}<Num --f={v} />{:else}<Num --g="2" />{/if}{#each xs as x (x)}<Num --h={x} />{/each}</mrow><Option /></math><div><Num2 --d={v} /></div>
