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
	const c0 = (node) => ({ delay: 0, duration: 220, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 100, easing: linear });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c1][typeof p === 'number' ? p : 0] ?? c1;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state([1,2,4]);
	let v2 = $state(true);
	let v3 = $state(0);
	let v4 = $state(t1);
</script>

<button onclick={() => { v1 = [1,2]; }}>s0</button>
<button onclick={() => { v1 = [2,3,4]; }}>s1</button>
<button onclick={() => { v3 = 1; }}>s2</button>
<button onclick={() => { v1 = [1]; }}>s3</button>
<button onclick={() => { v2 = false; }}>s4</button>

<output>
	<svelte:boundary>
		{#if v2}
			<div id="e1">
				{#each v1 as k1 (k1)}
					<p id="e2-{k1}" in:v0 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
				{/each}
			</div>
		{/if}
		{#key v3}
			<p id="e3-{v3}" out:v4 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
