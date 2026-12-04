<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	let v0 = $state([1]);
	let v1 = $state(t0);
	let v2 = $state(t1);
	let v3 = $state(true);
	let v4 = $state(t2);
</script>

<button onclick={() => { v0 = [1,3,4,2]; }}>s0</button>
<button onclick={() => { v3 = false; }}>s1</button>
<button onclick={() => { v0 = [4,2,3]; }}>s2</button>
<button onclick={() => { v3 = true; }}>s3</button>
<button onclick={() => { v3 = false; }}>s4</button>

<output>
	{#each v0 as k0 (k0)}
		<div id="e1-{k0}" in:v1 out:v2>
			<p id="e2-{k0}">2</p>
		</div>
	{/each}
	{#if v3}
		<div id="e3" out:v4>
			<p id="e4">4</p>
		</div>
	{/if}
</output>
