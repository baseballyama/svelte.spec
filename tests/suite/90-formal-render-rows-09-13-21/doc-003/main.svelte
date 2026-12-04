<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 20, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	let v0 = $state(false);
	let v1 = $state(t0);
	let v2 = $state(t1);
</script>

<button onclick={() => { v0 = true; }}>s0</button>
<button onclick={() => { v0 = false; }}>s1</button>
<button onclick={() => { v0 = true; }}>s2</button>
<button onclick={() => { v0 = false; }}>s3</button>

<output>
	{#if v0}
		<p id="e1" in:v1 out:v2>1</p>
	{/if}
</output>
