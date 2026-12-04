<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 20, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 20, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c4 = () => ({ delay: 0, duration: 60, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c5 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	const t4 = () => c4();
	const t5 = () => c5();
	let v0 = $state(1);
	let v1 = $state(t0);
	let v2 = $state(0);
	let v3 = $state(t1);
	let v4 = $state(t2);
	let v5 = $state(2);
	let v6 = $state(t3);
	let v7 = $state(true);
	let v8 = $state(t4);
	let v9 = $state([4,2,3]);
	let v10 = $state(t5);
</script>

<button onclick={() => { v0 = 3; }}>s0</button>
<button onclick={() => { v7 = false; }}>s1</button>
<button onclick={() => { v9 = []; }}>s2</button>
<button onclick={() => { v7 = true; }}>s3</button>
<button onclick={() => { v7 = false; }}>s4</button>
<button onclick={() => { v9 = [4]; }}>s5</button>
<button onclick={() => { v7 = true; }}>s6</button>
<button onclick={() => { v7 = false; }}>s7</button>
<button onclick={() => { v9 = [1,4,3,2]; }}>s8</button>
<button onclick={() => { v7 = true; }}>s9</button>
<button onclick={() => { v9 = [1]; }}>s10</button>
<button onclick={() => { v2 = 2; }}>s11</button>
<button onclick={() => { v5 = 0; }}>s12</button>
<button onclick={() => { v7 = false; }}>s13</button>
<button onclick={() => { v9 = [4,2,1,3]; }}>s14</button>
<button onclick={() => { v7 = true; }}>s15</button>
<button onclick={() => { v7 = false; }}>s16</button>
<button onclick={() => { v9 = [3]; }}>s17</button>
<button onclick={() => { v7 = true; }}>s18</button>

<output>
	<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" in:v1>
		{#key v2}
			<p id="e2-{v0}-{v2}" in:v3 out:v4>2</p>
		{/key}
	</svelte:element>
	{#key v5}
		<div id="e3-{v5}" transition:v6>
			{#if v7}
				<div id="e4-{v5}" transition:v8>
					{#each v9 as k4 (k4)}
						<p id="e5-{v5}-{k4}" in:v10>5</p>
					{/each}
				</div>
			{/if}
		</div>
	{/key}
</output>
