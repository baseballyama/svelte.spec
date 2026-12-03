<script>
	import { installInert } from './inert.js';
	import { cubicOut } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 20, duration: 100, easing: cubicOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	let v0 = $state([]);
	let v1 = $state(t0);
</script>

<button onclick={() => { v0 = [2,1,3,4]; }}>s0</button>
<button onclick={() => { v1 = t0; }}>s1</button>
<button onclick={() => { v0 = []; }}>s2</button>
<button onclick={() => { v0 = [1]; }}>s3</button>
<button onclick={() => { v0 = [4,2]; }}>s4</button>

<output>
	<svelte:boundary>
		{#each v0 as k0 (k0)}
			<p id="e1-{k0}" in:v1|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>1</p>
		{/each}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
