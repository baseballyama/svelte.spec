<script>
	import Bound from './Bound.svelte';
	// the outerHeight property is read through a getter installed here, so that it has its initial
	// value when the binding is set up; the test restores it
	const holder = window;
	const P = (globalThis.__ro = { sets: [], prop: 800, holder, saved: Object.getOwnPropertyDescriptor(holder, "outerHeight") });
	Object.defineProperty(holder, "outerHeight", { configurable: true, get: () => P.prop });
	let value = $state('unset');
	P.set = (v) => (value = v);
	let show = $state(true);
	const steps = [
		() => { value = 99; },
		() => { value = 99; },
		() => { value = "mine"; },
		() => { value = "mine"; },
	];
	let step = 0;
</script>

{#if show}<Bound />{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>destroy</button>
<output>{JSON.stringify(value)}</output>
