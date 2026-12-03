<script>
	import Bound from './Bound.svelte';
	// the innerHeight property is read through a getter installed here, so that it has its initial
	// value when the binding is set up; the test restores it
	const holder = window;
	const P = (globalThis.__ro = { sets: [], prop: 600, holder, saved: Object.getOwnPropertyDescriptor(holder, "innerHeight") });
	Object.defineProperty(holder, "innerHeight", { configurable: true, get: () => P.prop });
	let value = $state('unset');
	P.set = (v) => (value = v);
	let show = $state(true);
	const steps = [
		() => { value = 99; },
	];
	let step = 0;
</script>

{#if show}<Bound />{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>destroy</button>
<output>{JSON.stringify(value)}</output>
