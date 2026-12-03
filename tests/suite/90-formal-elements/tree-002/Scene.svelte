<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(false);
	let xs = $state([4,2,5]);
	const steps = [
		() => { x = "bc"; b = false; xs = [1,4,2,3]; },
		() => { x = 5; b = true; xs = [5,2,3]; },
		() => { x = "a"; b = true; xs = [1,5]; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L">{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}<row data-n={x}>{x}</row>{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}u-v{x}</box>
