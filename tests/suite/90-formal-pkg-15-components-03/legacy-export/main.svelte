<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	export let X = A;
	const steps = [
		() => { X = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
