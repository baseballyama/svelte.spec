<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c4 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c5 = () => ({ delay: 20, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c6 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	const t4 = () => c4();
	const t5 = () => c5();
	const t6 = () => c6();
	let v0 = $state([3,1]);
	let v1 = $state(t0);
	let v2 = $state(true);
	let v3 = $state(t1);
	let v4 = $state([2,3,4]);
	let v5 = $state(t2);
	let v6 = $state(t3);
	let v7 = $state(2);
	let v8 = $state(t4);
	let v9 = $state(false);
	let v10 = $state(t5);
	let v11 = $state(t6);
</script>

<button onclick={() => { v2 = false; }}>s0</button>
<button onclick={() => { v7 = null; }}>s1</button>
<button onclick={() => { v2 = true; }}>s2</button>
<button onclick={() => { v7 = null; }}>s3</button>
<button onclick={() => { v2 = false; }}>s4</button>
<button onclick={() => { v7 = 2; }}>s5</button>
<button onclick={() => { v2 = true; }}>s6</button>
<button onclick={() => { v7 = 1; }}>s7</button>
<button onclick={() => { v2 = false; }}>s8</button>
<button onclick={() => { v9 = true; }}>s9</button>
<button onclick={() => { v2 = true; }}>s10</button>
<button onclick={() => { v0 = [4]; }}>s11</button>

<output>
	{#each v0 as k0 (k0)}
		<div id="e1-{k0}" in:v1>
			<p id="e2-{k0}">2</p>
		</div>
	{/each}
	{#if v2}
		<div id="e3" transition:v3>
			{#each v4 as k2 (k2)}
				<p id="e4-{k2}" in:v5 out:v6>4</p>
			{/each}
			<div id="e5">
				<svelte:element this={v7 === null ? null : T[v7 - 1]} id="e6-{v7}" transition:v8>
					{#if v9}
						<p id="e7-{v7}" in:v10 out:v11>7</p>
					{/if}
				</svelte:element>
				<p id="e8">8</p>
			</div>
		</div>
	{/if}
</output>
