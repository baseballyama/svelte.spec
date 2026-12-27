<script>
	import Tree from './Tree.svelte';
	let v = $state.raw("red");
	let w = $state.raw("lime");
	const steps = [
		() => {},
		() => { v = null; w = "lime"; },
		() => { v = "green"; w = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Tree depth={2} v={v} --c={w} /><Tree depth={0} v={v} />
