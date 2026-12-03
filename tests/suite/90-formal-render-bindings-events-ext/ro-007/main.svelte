<script>
	// the naturalHeight property is read through a getter installed here, so that it has its initial
	// value when the binding is set up; the test restores it
	const holder = window.HTMLImageElement.prototype;
	const P = (globalThis.__ro = { sets: [], prop: 40, holder, saved: Object.getOwnPropertyDescriptor(holder, "naturalHeight") });
	Object.defineProperty(holder, "naturalHeight", { configurable: true, get: () => P.prop });
	let value = $state('unset');
	P.set = (v) => (value = v);
	let show = $state(true);
	const steps = [
		() => { value = 99; },
	];
	let step = 0;
</script>

{#if show}<img bind:naturalHeight={null, (v) => { P.sets.push(v); P.set(v); }} />{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>destroy</button>
<output>{JSON.stringify(value)}</output>
