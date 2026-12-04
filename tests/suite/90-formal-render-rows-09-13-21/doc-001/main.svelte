<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	let v0 = $state(true);
	let v1 = $state(t0);
	let v2 = $state(true);
	let v3 = $state(t1);
</script>

<button onclick={() => { v2 = false; }}>s0</button>
<button onclick={() => { v2 = true; }}>s1</button>
<button onclick={() => { v0 = false; }}>s2</button>
<button onclick={() => { v0 = true; }}>s3</button>
<button onclick={() => { v2 = false; }}>s4</button>
<button onclick={() => { v0 = false; }}>s5</button>
<button onclick={() => { v0 = true; }}>s6</button>
<button onclick={() => { v0 = false; }}>s7</button>

<output>
	{#if v0}
		<p id="e1" transition:v1>1</p>
	{/if}
	{#if v2}
		<p id="e2" transition:v3>2</p>
	{/if}
</output>
