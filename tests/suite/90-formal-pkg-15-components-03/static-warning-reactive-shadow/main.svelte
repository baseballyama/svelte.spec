<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	let Y = $state(B);
	const steps = [
		() => { X = C; },
		() => { Y = C; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#each [Y] as X}<X />{/each}<X />
