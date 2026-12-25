<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let on = $state(false);
	const X = $derived.by(() => on ? B : A);
	const steps = [
		() => { on = true; },
		() => { on = false; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X />
