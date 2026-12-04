<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	let v0 = $state([4,3]);
	let v1 = $state(t0);
	let v2 = $state(2);
	let v3 = $state(t1);
	let v4 = $state(t2);
	let v5 = $state([1,4]);
</script>

<button onclick={() => { v2 = 1; }}>s0</button>
<button onclick={() => { v5 = [4]; }}>s1</button>
<button onclick={() => { v0 = [3,2,1,4]; }}>s2</button>
<button onclick={() => { v0 = []; }}>s3</button>
<button onclick={() => { v5 = [2,3,1,4]; }}>s4</button>
<button onclick={() => { v0 = []; }}>s5</button>

<output>
	{#each v0 as k0 (k0)}
		<p id="e1-{k0}" transition:v1>1</p>
	{/each}
	{#key v2}
		<div id="e2-{v2}" in:v3 out:v4>
			{#each v5 as k2 (k2)}
				<div id="e3-{v2}-{k2}">
					<p id="e4-{v2}-{k2}">4</p>
				</div>
			{/each}
		</div>
	{/key}
</output>
