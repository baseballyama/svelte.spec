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
	const c0 = (node) => ({ delay: 0, duration: 260, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 0, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 0, duration: 100, easing: linear, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c3 = (node) => ({ delay: 0, duration: 220, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c4 = (node) => ({ delay: 0, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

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
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t2(node, p, o) {
		log(node.id, 'call 2 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c3][typeof p === 'number' ? p : 0] ?? c3;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(t1);
	let v2 = $state(t2);
	let v3 = $state(0);
</script>

<button onclick={() => { v3 = 1; }}>s0</button>

<output>
	<svelte:boundary>
		{#key v3}
			<div id="e1-{v3}" out:v0|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
				<p id="e4-{v3}" out:v2 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>4</p>
			</div>
			<p id="e2-{v3}" transition:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
			<p id="e3-{v3}">3</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
