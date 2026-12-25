<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = $state(A);
	const steps = [
		() => { X = B; },
		() => { X = B; },
		() => { X = C; X = B; },
		() => { X = A; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />{#each [1] as i}<X />{/each}
