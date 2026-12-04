<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 20, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 20, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 20, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	let v0 = $state(true);
	let v1 = $state(true);
	let v2 = $state(t0);
	let v3 = $state([2]);
	let v4 = $state(t1);
	let v5 = $state(t2);
	let v6 = $state(t3);
</script>

<button onclick={() => { v1 = false; }}>s0</button>
<button onclick={() => { v0 = false; }}>s1</button>
<button onclick={() => { v0 = true; }}>s2</button>
<button onclick={() => { v0 = false; }}>s3</button>
<button onclick={() => { v1 = true; }}>s4</button>
<button onclick={() => { v0 = true; }}>s5</button>
<button onclick={() => { v1 = false; }}>s6</button>
<button onclick={() => { v1 = true; }}>s7</button>
<button onclick={() => { v3 = [1,4,3]; }}>s8</button>

<output>
	<div id="e6">
		<p id="e7">7</p>
	</div>
	{#if v0}
		<div id="e1">
			{#if v1}
				<p id="e2" transition:v2>2</p>
			{/if}
		</div>
	{/if}
	{#each v3 as k2 (k2)}
		<div id="e3-{k2}" in:v4 out:v5>
			<div id="e4-{k2}" in:v6>
				<p id="e5-{k2}">5</p>
			</div>
		</div>
	{/each}
</output>
