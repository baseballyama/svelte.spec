<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("a");
	let b = $state(true);
	let xs = $state([]);
	const steps = [
		() => { x = 5; b = true; xs = [4]; },
		() => { x = 5; b = true; xs = [1,3]; },
		() => { x = "a"; b = false; xs = [1]; },
		() => { x = "bc"; b = false; xs = [2,4,5]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
