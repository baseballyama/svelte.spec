<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 20, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c4 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	const t4 = () => c4();
	let v0 = $state(2);
	let v1 = $state(t0);
	let v2 = $state(true);
	let v3 = $state(t1);
	let v4 = $state(t2);
	let v5 = $state(t3);
	let v6 = $state([3,4,2]);
	let v7 = $state(t4);
</script>

<button onclick={() => { v6 = [1,2,3,4]; }}>s0</button>
<button onclick={() => { v0 = 1; }}>s1</button>
<button onclick={() => { v2 = false; }}>s2</button>
<button onclick={() => { v6 = [3,4,2]; }}>s3</button>
<button onclick={() => { v0 = null; }}>s4</button>
<button onclick={() => { v2 = true; }}>s5</button>

<output>
	<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" transition:v1>
		{#if v2}
			<div id="e2-{v0}" in:v3>
				<div id="e3-{v0}" in:v4>
					<p id="e4-{v0}" in:v5>4</p>
				</div>
			</div>
		{/if}
	</svelte:element>
	{#each v6 as k2 (k2)}
		<p id="e5-{k2}" transition:v7>5</p>
	{/each}
</output>
