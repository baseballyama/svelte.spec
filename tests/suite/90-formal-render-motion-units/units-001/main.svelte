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

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(false);
	let v2 = $state(2);
	let v3 = $state(t0);
	let v4 = $state(1);
</script>

<button onclick={() => { v2 = 1; }}>s0</button>
<button onclick={() => { v2 = 1; }}>s1</button>
<button onclick={() => { v1 = true; }}>s2</button>
<button onclick={() => { v1 = true; }}>s3</button>

<output>
	<svelte:boundary>
		{#if v1}
			<p id="e1" out:v0 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>1</p>
		{/if}
		{#key v2}
			<p id="e2-{v2}" out:v3|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v4)}>2</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
