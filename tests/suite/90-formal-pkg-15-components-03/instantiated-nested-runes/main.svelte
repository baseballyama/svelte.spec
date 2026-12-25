<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	let show = $state(false);
	let k = $state(1);
	const steps = [
		() => { X = B; k = 2; },
		() => { show = true; },
		() => { X = C; },
		() => { k = 3; },
		() => { show = false; },
		() => { X = A; show = true; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#if show}<X />{#key k}<X />{/key}{/if}
