<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = A;
	let show = $state(false);
	const steps = [
		() => { X = B; },
		() => { show = true; },
		() => { X = C; },
		() => { show = false; },
		() => { show = true; },
		() => { X = A; show = false; },
		() => { show = true; X = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />{#if show}<X />{/if}<X />
