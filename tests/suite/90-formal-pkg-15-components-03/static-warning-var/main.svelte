<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	var X = A;
	const steps = [
		() => { X = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
