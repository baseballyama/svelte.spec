<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	let v0 = $state(false);
	let v1 = $state(t0);
</script>

<button onclick={() => { v0 = true; }}>s0</button>
<button onclick={() => { v0 = false; }}>s1</button>
<button onclick={() => { v0 = true; }}>s2</button>
<button onclick={() => { v0 = false; }}>s3</button>
<button onclick={() => { v0 = true; }}>s4</button>
<button onclick={() => { v0 = false; }}>s5</button>
<button onclick={() => { v0 = true; }}>s6</button>

<output>
	{#if v0}
		<p id="e1" transition:v1>1</p>
	{/if}
</output>
