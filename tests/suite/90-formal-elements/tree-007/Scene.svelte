<svelte:options customRenderer="./renderer.js" />

<script>
	let x = $state(0);
	let b = $state(true);
	let xs = $state([3,2]);
	const steps = [
		() => { x = "a"; b = false; xs = [4,5,3]; },
		() => { x = 5; b = false; xs = []; }
	];
	export function step(i) {
		steps[i]();
	}
</script>

<box k={x} label="L"><row data-n={x}>{x}</row><row data-n={x}>{x}</row>{#each xs as item (item)}<leaf k={item}>{item}</leaf>{/each}{#if b}<cell k={x}>yes</cell>{/if}</box>
