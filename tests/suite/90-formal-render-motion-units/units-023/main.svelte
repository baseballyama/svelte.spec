<script>
	import { installInert } from './inert.js';
	import { quadIn } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 0, duration: 100, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	let v0 = $state(1);
	let v1 = $state(t0);
</script>

<button onclick={() => { v0 = null; }}>s0</button>
<button onclick={() => { v1 = t0; v0 = 3; }}>s1</button>
<button onclick={() => { v1 = t0; }}>s2</button>
<button onclick={() => { v0 = 2; }}>s3</button>
<button onclick={() => { v0 = 3; }}>s4</button>
<button onclick={() => { v0 = null; }}>s5</button>
<button onclick={() => { v1 = t0; }}>s6</button>

<output>
	<svelte:boundary>
		<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" in:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
		</svelte:element>
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
