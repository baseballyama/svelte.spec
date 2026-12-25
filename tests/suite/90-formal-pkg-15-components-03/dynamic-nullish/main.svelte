<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = $state.raw(null);
	const steps = [
		() => { X = A; },
		() => { X = undefined; },
		() => { X = null; },
		() => { X = A; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
