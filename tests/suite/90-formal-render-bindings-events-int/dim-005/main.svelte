<script module>
	import './setup.js';
</script>

<script>
	// the clientHeight property is a getter installed here on Element.prototype; the test restores it
	const proto = window.Element.prototype;
	const D = (globalThis.__dim = { sets: [], prop: 0, proto, saved: Object.getOwnPropertyDescriptor(proto, "clientHeight") });
	Object.defineProperty(proto, "clientHeight", { configurable: true, get: () => D.prop });
	let show = $state(true);
</script>

{#if show}<div bind:clientHeight={null, (v) => D.sets.push(v)}></div>{/if}
<button onclick={() => (show = false)}>destroy</button>
