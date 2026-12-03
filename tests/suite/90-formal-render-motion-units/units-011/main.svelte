<script>
	import { installInert } from './inert.js';
	import { linear } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 50, duration: 200, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 0, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0, c1][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	let v0 = $state(2);
	let v1 = $state(t0);
	let v2 = $state(0);
	let v3 = $state([2,4]);
	let v4 = $state(t0);
	let v5 = $state(1);
	let v6 = $state(2);
	let v7 = $state(false);
</script>

<button onclick={() => { v1 = t0; }}>s0</button>
<button onclick={() => { v5 = 0; v7 = true; }}>s1</button>
<button onclick={() => { v0 = 3; }}>s2</button>
<button onclick={() => { v3 = [1,2,4]; v5 = 3; }}>s3</button>
<button onclick={() => { v3 = [1,3,2]; }}>s4</button>
<button onclick={() => { v7 = true; }}>s5</button>
<button onclick={() => { v3 = [1,2,3,4]; }}>s6</button>

<output>
	<svelte:boundary>
		<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" in:v1|global={v2} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
			<div id="e2-{v0}">
				{#each v3 as k1 (k1)}
					<p id="e3-{v0}-{k1}" in:v4={v5} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
				{/each}
			</div>
		</svelte:element>
		{#if v7}
			<p id="e4" {@attach (node) => () => log(node.id, 'teardown ' + v6)}>4</p>
		{/if}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
