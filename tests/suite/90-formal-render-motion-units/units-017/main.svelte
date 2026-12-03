<script>
	import { installInert } from './inert.js';
	import { linear, quadIn } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 0, duration: 0, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 50, duration: 0, easing: quadIn, css: (t) => `opacity: ${t}` });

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
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	let v0 = $state([1,4]);
	let v1 = $state(t0);
	let v2 = $state(2);
	let v3 = $state(2);
	let v4 = $state(t1);
	let v5 = $state(false);
</script>

<button onclick={() => { v2 = 1; }}>s0</button>
<button onclick={() => { v5 = true; }}>s1</button>
<button onclick={() => { v2 = 1; }}>s2</button>
<button onclick={() => { v2 = 3; v0 = [2,1]; }}>s3</button>

<output>
	<svelte:boundary>
		{#each v0 as k0 (k0)}
			<p id="e1-{k0}" transition:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>1</p>
		{/each}
		{#key v2}
			<div id="e2-{v2}" {@attach (node) => () => log(node.id, 'teardown ' + v3)}>
				{#if v5}
					<p id="e3-{v2}" in:v4 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
				{/if}
			</div>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
