<script>
	import { installInert } from './inert.js';

	installInert();

	const T = ["div","section","article"];
	const c0 = () => ({ delay: 0, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c1 = () => ({ delay: 20, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c2 = () => ({ delay: 20, duration: 100, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const c3 = () => ({ delay: 0, duration: 140, css: (/** @type {number} */ t) => `opacity: ${t}` });
	const t0 = () => c0();
	const t1 = () => c1();
	const t2 = () => c2();
	const t3 = () => c3();
	let v0 = $state(2);
	let v1 = $state(t0);
	let v2 = $state(t1);
	let v3 = $state(true);
	let v4 = $state(t2);
	let v5 = $state(true);
	let v6 = $state(t3);
</script>

<button onclick={() => { v0 = 1; }}>s0</button>
<button onclick={() => { v3 = false; }}>s1</button>
<button onclick={() => { v5 = false; }}>s2</button>
<button onclick={() => { v3 = true; }}>s3</button>
<button onclick={() => { v3 = false; }}>s4</button>
<button onclick={() => { v5 = true; }}>s5</button>
<button onclick={() => { v3 = true; }}>s6</button>
<button onclick={() => { v3 = false; }}>s7</button>
<button onclick={() => { v3 = true; }}>s8</button>
<button onclick={() => { v3 = false; }}>s9</button>
<button onclick={() => { v5 = false; }}>s10</button>
<button onclick={() => { v3 = true; }}>s11</button>
<button onclick={() => { v3 = false; }}>s12</button>
<button onclick={() => { v5 = true; }}>s13</button>
<button onclick={() => { v3 = true; }}>s14</button>
<button onclick={() => { v5 = false; }}>s15</button>

<output>
	<div id="e6">
		<div id="e7">
			<p id="e8">8</p>
		</div>
	</div>
	{#key v0}
		<div id="e1-{v0}" in:v1 out:v2>
			{#if v3}
				<div id="e2-{v0}" transition:v4>
					{#if v5}
						<div id="e3-{v0}" out:v6>
							<p id="e4-{v0}">4</p>
						</div>
					{/if}
				</div>
			{/if}
			<p id="e5-{v0}">5</p>
		</div>
	{/key}
</output>
