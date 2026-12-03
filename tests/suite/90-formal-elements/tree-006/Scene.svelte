<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(true);
	let xs = $state([4,2,5,3]);
	const steps = [
		() => { x = "a"; b = true; xs = [5,3,2,1]; },
		() => { x = "a"; b = false; xs = [3,5,1]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
