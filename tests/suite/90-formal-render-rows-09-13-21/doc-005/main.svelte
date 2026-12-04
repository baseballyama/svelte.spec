<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 20, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	let v0 = $state([1]);
	let v1 = $state(t0);
</script>

<button onclick={() => { v0 = []; }}>s0</button>
<button onclick={() => { v0 = [4,3,2,1]; }}>s1</button>
<button onclick={() => { v0 = [1,3]; }}>s2</button>
<button onclick={() => { v0 = [1,3,2]; }}>s3</button>
<button onclick={() => { v0 = []; }}>s4</button>
<button onclick={() => { v0 = [3,2]; }}>s5</button>

<output>
	{#each v0 as k0 (k0)}
		<p id="e1-{k0}" transition:v1>1</p>
	{/each}
</output>
