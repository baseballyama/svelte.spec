<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(null);
	let b = $state(false);
	let xs = $state([4]);
	const steps = [
		() => { x = null; b = true; xs = [5,2,1]; },
		() => { x = null; b = true; xs = [5,2,3]; },
		() => { x = "a"; b = true; xs = [2,3,5]; },
		() => { x = 0; b = false; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}</box>
