<script>
	import { installInert } from './inert.js';
	import { cubicInOut, linear } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 30, duration: 180, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 80, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 20, duration: 100, easing: linear, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c1][typeof p === 'number' ? p : 0] ?? c1;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t2(node, p, o) {
		log(node.id, 'call 2 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c2][typeof p === 'number' ? p : 0] ?? c2;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(t1);
	let v2 = $state([3,1]);
	let v3 = $state(true);
	let v4 = $state(0);
	let v5 = $state(t2);
</script>

<button onclick={() => { v2 = []; }}>s0</button>
<button onclick={() => { v3 = false; }}>s1</button>
<button onclick={() => { v3 = true; }}>s2</button>
<button onclick={() => { v2 = []; }}>s3</button>
<button onclick={() => { v2 = [2,4,3,1]; }}>s4</button>

<output>
	<svelte:boundary>
		{#if v3}
			<div id="e1" in:v0 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
				{#each v2 as k1 (k1)}
					<p id="e2-{k1}" transition:v1|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
				{/each}
			</div>
		{/if}
		{#key v4}
			<p id="e3-{v4}" out:v5|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
