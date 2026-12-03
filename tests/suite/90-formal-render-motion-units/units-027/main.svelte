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
	const c0 = (node) => ({ delay: 0, duration: 120, easing: cubicOut, css: (t) => `opacity: ${t}` });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	let v0 = $state(2);
	let v1 = $state(t0);
	let v2 = $state(1);
</script>

<button onclick={() => { v1 = t0; }}>s0</button>
<button onclick={() => { v1 = t0; }}>s1</button>
<button onclick={() => { v0 = 2; }}>s2</button>
<button onclick={() => { v0 = 1; v1 = t0; }}>s3</button>

<output>
	<svelte:boundary>
		{#key v0}
			<p id="e1-{v0}" out:v1|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} {@attach (node) => () => log(node.id, 'teardown ' + v2)}>1</p>
		{/key}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
