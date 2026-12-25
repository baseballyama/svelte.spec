<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let { X = A } = $props();
	const steps = [
		() => { X = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
