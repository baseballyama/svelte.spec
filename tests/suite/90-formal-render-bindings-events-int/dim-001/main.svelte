<script module>
	import './setup.js';
</script>

<script>
	// the offsetHeight property is a getter installed here on HTMLElement.prototype; the test restores it
	const proto = window.HTMLElement.prototype;
	const D = (globalThis.__dim = { sets: [], prop: 0, proto, saved: Object.getOwnPropertyDescriptor(proto, "offsetHeight") });
	Object.defineProperty(proto, "offsetHeight", { configurable: true, get: () => D.prop });
	let show = $state(true);
</script>

{#if show}<div bind:offsetHeight={null, (v) => D.sets.push(v)}></div>{/if}
<button onclick={() => (show = false)}>destroy</button>
