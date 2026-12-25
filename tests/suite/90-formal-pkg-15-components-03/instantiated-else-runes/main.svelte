<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	let n = $state(1);
	const steps = [
		() => { X = B; },
		() => { n = 2; },
		() => { X = C; },
		() => { n = 3; },
		() => { X = A; },
		() => { n = 4; },
		() => { n = 1; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#if n === 1}<X />{:else if n === 2}<X /><X />{:else}<X />{/if}
