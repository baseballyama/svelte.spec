<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(true);
	let xs = $state([]);
	const steps = [
		() => { x = "bc"; b = true; xs = [1,5]; },
		() => { x = "bc"; b = true; xs = [3,1]; },
		() => { x = "bc"; b = false; xs = [3,1,5]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
