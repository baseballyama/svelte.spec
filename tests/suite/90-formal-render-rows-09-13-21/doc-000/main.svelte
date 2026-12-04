<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	let v0 = $state(true);
	let v1 = $state(t0);
	let v2 = $state(0);
	let v3 = $state(t1);
	let v4 = $state([2,4]);
	let v5 = $state(t2);
</script>

<button onclick={() => { v2 = 1; }}>s0</button>
<button onclick={() => { v4 = [2]; }}>s1</button>
<button onclick={() => { v2 = 2; }}>s2</button>
<button onclick={() => { v0 = false; }}>s3</button>
<button onclick={() => { v0 = true; }}>s4</button>
<button onclick={() => { v2 = 0; }}>s5</button>
<button onclick={() => { v4 = [4,3]; }}>s6</button>

<output>
	{#if v0}
		<div id="e1" in:v1>
			{#key v2}
				<p id="e2-{v2}" out:v3>2</p>
			{/key}
		</div>
	{/if}
	{#each v4 as k2 (k2)}
		<div id="e3-{k2}" out:v5>
			<p id="e4-{k2}">4</p>
		</div>
	{/each}
</output>
