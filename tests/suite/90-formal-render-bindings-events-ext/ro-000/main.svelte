<script>
	// the duration property is read through a getter installed here, so that it has its initial
	// value when the binding is set up; the test restores it
	const holder = window.HTMLVideoElement.prototype;
	const P = (globalThis.__ro = { sets: [], prop: 0, holder, saved: Object.getOwnPropertyDescriptor(holder, "duration") });
	Object.defineProperty(holder, "duration", { configurable: true, get: () => P.prop });
	let value = $state('unset');
	P.set = (v) => (value = v);
	let show = $state(true);
	const steps = [
		() => { value = 99; },
		() => { value = 99; },
		() => { value = "mine"; },
	];
	let step = 0;
</script>

{#if show}<video bind:duration={null, (v) => { P.sets.push(v); P.set(v); }}></video>{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>destroy</button>
<output>{JSON.stringify(value)}</output>
