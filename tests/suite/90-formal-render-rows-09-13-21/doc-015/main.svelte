<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	let v0 = $state(true);
	let v1 = $state(t0);
	let v2 = $state(t1);
	let v3 = $state([3]);
	let v4 = $state(t2);
</script>

<button onclick={() => { v0 = false; }}>s0</button>
<button onclick={() => { v0 = true; }}>s1</button>
<button onclick={() => { v0 = false; }}>s2</button>
<button onclick={() => { v0 = true; }}>s3</button>
<button onclick={() => { v0 = false; }}>s4</button>
<button onclick={() => { v3 = [1]; }}>s5</button>
<button onclick={() => { v0 = true; }}>s6</button>
<button onclick={() => { v0 = false; }}>s7</button>

<output>
	{#if v0}
		<p id="e1" in:v1 out:v2>1</p>
	{/if}
	{#each v3 as k1 (k1)}
		<p id="e2-{k1}" in:v4>2</p>
	{/each}
</output>
