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
	const c0 = (node) => ({ delay: 0, duration: 80, easing: linear, css: (t) => `opacity: ${t}` });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	let v0 = $state(t0);
	let v1 = $state(0);
	let v2 = $state(true);
</script>

<button onclick={() => { v1 = 2; }}>s0</button>
<button onclick={() => { v0 = t0; }}>s1</button>
<button onclick={() => { v2 = false; }}>s2</button>

<output>
	<svelte:boundary>
		{#if v2}
			<p id="e1">1</p>
			<p id="e2" out:v0={v1} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
		{/if}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
