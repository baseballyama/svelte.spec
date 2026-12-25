<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	const steps = [
		() => { X = B; },
		() => { X = C; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />{#each [1] as i}<X />{/each}
