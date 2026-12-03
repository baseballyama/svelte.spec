<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state("bc");
	let b = $state(false);
	let xs = $state([4,1,2,3]);
	const steps = [
		() => { x = null; b = false; xs = [5,3,4,1]; },
		() => { x = 5; b = true; xs = [3]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
