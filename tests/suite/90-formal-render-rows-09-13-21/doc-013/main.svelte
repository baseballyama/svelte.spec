<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	let v0 = $state(3);
	let v1 = $state(t0);
	let v2 = $state(t1);
</script>

<button onclick={() => { v0 = null; }}>s0</button>
<button onclick={() => { v0 = 2; }}>s1</button>
<button onclick={() => { v0 = 3; }}>s2</button>
<button onclick={() => { v0 = 1; }}>s3</button>
<button onclick={() => { v0 = 1; }}>s4</button>
<button onclick={() => { v0 = null; }}>s5</button>
<button onclick={() => { v0 = null; }}>s6</button>
<button onclick={() => { v0 = null; }}>s7</button>
<button onclick={() => { v0 = 1; }}>s8</button>

<output>
	<p id="e2" in:v2>2</p>
	<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" transition:v1>
	</svelte:element>
</output>
