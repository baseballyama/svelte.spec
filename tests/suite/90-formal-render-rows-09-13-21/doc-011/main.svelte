<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 20, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 0, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c4 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	const t4 = () => c4();
	let v0 = $state(true);
	let v1 = $state(t0);
	let v2 = $state(true);
	let v3 = $state(t1);
	let v4 = $state(true);
	let v5 = $state(t2);
	let v6 = $state(true);
	let v7 = $state(t3);
	let v8 = $state(1);
	let v9 = $state(1);
	let v10 = $state(t4);
</script>

<button onclick={() => { v6 = false; }}>s0</button>
<button onclick={() => { v8 = 0; }}>s1</button>
<button onclick={() => { v6 = true; }}>s2</button>
<button onclick={() => { v6 = false; }}>s3</button>
<button onclick={() => { v9 = 0; }}>s4</button>
<button onclick={() => { v6 = true; }}>s5</button>
<button onclick={() => { v0 = false; }}>s6</button>
<button onclick={() => { v0 = true; }}>s7</button>
<button onclick={() => { v0 = false; }}>s8</button>
<button onclick={() => { v4 = false; }}>s9</button>
<button onclick={() => { v0 = true; }}>s10</button>
<button onclick={() => { v0 = false; }}>s11</button>
<button onclick={() => { v0 = true; }}>s12</button>
<button onclick={() => { v0 = false; }}>s13</button>
<button onclick={() => { v4 = true; }}>s14</button>
<button onclick={() => { v0 = true; }}>s15</button>
<button onclick={() => { v8 = 2; }}>s16</button>
<button onclick={() => { v6 = false; }}>s17</button>

<output>
	{#if v0}
		<div id="e1" transition:v1>
			{#if v2}
				<div id="e2" out:v3>
					<div id="e3">
						{#if v4}
							<p id="e4" in:v5>4</p>
						{/if}
					</div>
				</div>
			{/if}
		</div>
	{/if}
	{#if v6}
		<div id="e5" in:v7>
			<div id="e6">
				{#key v8}
					<div id="e7-{v8}">
						{#key v9}
							<p id="e8-{v8}-{v9}" transition:v10>8</p>
						{/key}
						<p id="e9-{v8}">9</p>
					</div>
				{/key}
			</div>
		</div>
	{/if}
</output>
