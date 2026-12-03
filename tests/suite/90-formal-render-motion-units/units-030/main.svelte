<script>
	import { installInert } from './inert.js';
	import { cubicInOut, cubicOut, linear } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 0, duration: 100, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 100, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 50, duration: 120, easing: cubicOut, css: (t) => `opacity: ${t}` });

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

	let v0 = $state([1,3]);
	let v1 = $state(t0);
	let v2 = $state(t1);
	let v3 = $state(0);
</script>

<button onclick={() => { v1 = t0; }}>s0</button>
<button onclick={() => { v0 = [2,1,3,4]; }}>s1</button>
<button onclick={() => { v0 = [1,2,3]; }}>s2</button>
<button onclick={() => { v0 = [4]; }}>s3</button>
<button onclick={() => { v0 = [2,1]; }}>s4</button>

<output>
	<svelte:boundary>
		{#each v0 as k0 (k0)}
			<p id="e1-{k0}" in:v1 out:v2|global={v3} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>1</p>
		{/each}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
