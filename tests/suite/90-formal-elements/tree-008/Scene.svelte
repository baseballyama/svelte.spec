<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("a");
	let b = $state(true);
	let xs = $state([3,4,1,2]);
	const steps = [
		() => { x = 5; b = false; xs = [1,5]; },
		() => { x = "a"; b = false; xs = [5]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
