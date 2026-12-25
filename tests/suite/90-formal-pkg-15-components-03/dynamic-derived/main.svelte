<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let on = $state(false);
	let n = $state(1);
	const X = $derived(on ? B : A);
	const steps = [
		() => { on = true; },
		() => { n = 2; },
		() => { on = false; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
