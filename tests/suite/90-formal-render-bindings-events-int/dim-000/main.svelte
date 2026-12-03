<script module>
	import './setup.js';
</script>

<script>
	// the clientWidth property is a getter installed here on Element.prototype; the test restores it
	const proto = window.Element.prototype;
	const D = (globalThis.__dim = { sets: [], prop: 0, proto, saved: Object.getOwnPropertyDescriptor(proto, "clientWidth") });
	Object.defineProperty(proto, "clientWidth", { configurable: true, get: () => D.prop });
	let show = $state(true);
</script>

{#if show}<div bind:clientWidth={null, (v) => D.sets.push(v)}></div>{/if}
<button onclick={() => (show = false)}>destroy</button>
