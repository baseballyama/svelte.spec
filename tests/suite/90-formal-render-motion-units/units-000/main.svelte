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
	const c0 = (node) => ({ delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}` });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 30, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 50, duration: 60, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c1, c2][typeof p === 'number' ? p : 0] ?? c1;
		return c(node);
	}

	let v0 = $state(null);
	let v1 = $state(t0);
	let v2 = $state(3);
	let v3 = $state(t1);
	let v4 = $state(1);
</script>

<button onclick={() => { v0 = null; }}>s0</button>
<button onclick={() => { v0 = null; }}>s1</button>
<button onclick={() => { v3 = t0; }}>s2</button>
<button onclick={() => { v0 = 2; }}>s3</button>
<button onclick={() => { v0 = null; }}>s4</button>
<button onclick={() => { v0 = 1; }}>s5</button>

<output>
	<svelte:boundary>
		<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" transition:v1|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v2)}>
			<p id="e2-{v0}" transition:v3|global={v4} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
		</svelte:element>
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
