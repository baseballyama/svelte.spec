<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let Y = $state(A);
	const steps = [
		() => { Y = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{const X = $derived(Y)}<X />
