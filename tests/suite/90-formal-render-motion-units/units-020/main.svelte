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
	const c0 = (node) => ({ delay: 30, duration: 120, easing: linear, css: (t) => `opacity: ${t}` });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 0, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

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

	let v0 = $state([]);
	let v1 = $state(t0);
	let v2 = $state(3);
	let v3 = $state(0);
	let v4 = $state(t1);
	let v5 = $state(2);
</script>

<button onclick={() => { v3 = 0; }}>s0</button>
<button onclick={() => { v3 = 0; }}>s1</button>
<button onclick={() => { v3 = 1; }}>s2</button>
<button onclick={() => { v0 = [3,4,2]; }}>s3</button>

<output>
	<svelte:boundary>
		{#each v0 as k0 (k0)}
			<p id="e1-{k0}" out:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v2)}>1</p>
		{/each}
		{#key v3}
			<p id="e2-{v3}" transition:v4 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v5)}>2</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
