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
	const c0 = (node) => ({ delay: 30, duration: 120, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 50, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 0, duration: 100, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c3 = (node) => ({ delay: 0, duration: 200, easing: linear, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c4 = (node) => ({ delay: 50, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0, c1][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c2][typeof p === 'number' ? p : 0] ?? c2;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t2(node, p, o) {
		log(node.id, 'call 2 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c3, c4][typeof p === 'number' ? p : 0] ?? c3;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(0);
	let v2 = $state(0);
	let v3 = $state(false);
	let v4 = $state(t0);
	let v5 = $state(1);
	let v6 = $state(t1);
	let v7 = $state(t2);
	let v8 = $state(0);
	let v9 = $state(true);
</script>

<button onclick={() => { v3 = true; }}>s0</button>
<button onclick={() => { v5 = 1; v9 = false; }}>s1</button>
<button onclick={() => { v0 = t2; }}>s2</button>
<button onclick={() => { v8 = 0; }}>s3</button>

<output>
	<svelte:boundary>
		<div id="e2" in:v4|global={v5} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
			{#if v9}
				<p id="e3" in:v6|global out:v7={v8} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
				<p id="e4">4</p>
			{/if}
		</div>
		{#if v3}
			<p id="e1" in:v0={v1} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v2)}>1</p>
		{/if}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
