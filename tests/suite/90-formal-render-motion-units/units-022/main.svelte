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
	const c0 = (node) => ({ delay: 20, duration: 150, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	let v0 = $state(null);
	let v1 = $state(t0);
	let v2 = $state([1,2]);
	let v3 = $state(t0);
	let v4 = $state(t0);
	let v5 = $state(1);
	let v6 = $state(false);
</script>

<button onclick={() => { v0 = 3; }}>s0</button>
<button onclick={() => { v0 = 2; }}>s1</button>
<button onclick={() => { v2 = [1]; }}>s2</button>
<button onclick={() => { v2 = []; }}>s3</button>

<output>
	<svelte:boundary>
		<div id="e4" out:v3 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
			{#if v6}
				<p id="e5" out:v4|global={v5} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>5</p>
			{/if}
		</div>
		<svelte:element this={v0 === null ? null : T[v0 - 1]} id="e1-{v0}" in:v1 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
			<div id="e2-{v0}">
				{#each v2 as k1 (k1)}
					<p id="e3-{v0}-{k1}">3</p>
				{/each}
			</div>
		</svelte:element>
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
