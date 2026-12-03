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
	const c0 = (node) => ({ delay: 0, duration: 120, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 50, duration: 80, easing: linear, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 0, duration: 140, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c2][typeof p === 'number' ? p : 0] ?? c2;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(t1);
	let v2 = $state([2,1]);
	let v3 = $state(true);
</script>

<button onclick={() => { v2 = [1,3,4]; }}>s0</button>
<button onclick={() => { v3 = false; }}>s1</button>
<button onclick={() => { v3 = true; }}>s2</button>
<button onclick={() => { v2 = [2,4,1,3]; }}>s3</button>
<button onclick={() => { v2 = [2]; }}>s4</button>

<output>
	<svelte:boundary>
		{#if v3}
			<div id="e1" in:v0 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
				{#each v2 as k1 (k1)}
					<p id="e2-{k1}" transition:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
				{/each}
			</div>
		{/if}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
