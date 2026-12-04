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
	const c0 = (node) => ({ delay: 20, duration: 220, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));
	}

	let v0 = $state(t0);
	let v1 = $state([4,2]);
	let v2 = $state(true);
</script>

<button onclick={() => { v2 = false; }}>s0</button>
<button onclick={() => { v2 = true; }}>s1</button>
<button onclick={() => { v2 = false; }}>s2</button>
<button onclick={() => { v2 = true; }}>s3</button>
<button onclick={() => { v1 = [1,3,2,4]; }}>s4</button>

<output>
	<svelte:boundary>
		{#if v2}
			<div id="e1">
				{#each v1 as k1 (k1)}
					<p id="e2-{k1}" in:v0|global onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>2</p>
				{/each}
			</div>
		{/if}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
