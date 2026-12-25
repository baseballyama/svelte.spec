<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	let k = $state(1);
	const steps = [
		() => { X = B; },
		() => { k = 1; },
		() => { k = 2; },
		() => { X = C; k = 3; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#key k}<X />{#each [1, 2] as i}<X />{/each}{/key}
