<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 20, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c4 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	const t4 = () => c4();
	let v0 = $state(true);
	let v1 = $state(t0);
	let v2 = $state([3,2,4]);
	let v3 = $state(t1);
	let v4 = $state(true);
	let v5 = $state(t2);
	let v6 = $state(t3);
	let v7 = $state(true);
	let v8 = $state(t4);
</script>

<button onclick={() => { v4 = false; }}>s0</button>
<button onclick={() => { v7 = false; }}>s1</button>
<button onclick={() => { v4 = true; }}>s2</button>
<button onclick={() => { v7 = true; }}>s3</button>
<button onclick={() => { v0 = false; }}>s4</button>
<button onclick={() => { v2 = [2,3]; }}>s5</button>
<button onclick={() => { v0 = true; }}>s6</button>
<button onclick={() => { v7 = false; }}>s7</button>
<button onclick={() => { v4 = false; }}>s8</button>
<button onclick={() => { v2 = [2]; }}>s9</button>
<button onclick={() => { v0 = false; }}>s10</button>
<button onclick={() => { v7 = true; }}>s11</button>
<button onclick={() => { v4 = true; }}>s12</button>

<output>
	{#if v0}
		<div id="e1" in:v1>
			{#each v2 as k1 (k1)}
				<p id="e2-{k1}" transition:v3>2</p>
			{/each}
		</div>
	{/if}
	{#if v4}
		<div id="e3" in:v5 out:v6>
			{#if v7}
				<p id="e4" out:v8>4</p>
			{/if}
		</div>
	{/if}
</output>
