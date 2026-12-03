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
	const c0 = (node) => ({ delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 100, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */
	function a1(node, { from, to }) {
		log(node.id, 'anim ' + from.top + ' ' + to.top);
		return c1(node);
	}

	let v0 = $state(t0);
	let v1 = $state([4,3]);
</script>

<button onclick={() => { v1 = [3,4]; }}>s0</button>
<button onclick={() => { v1 = [4,3]; }}>s1</button>
<button onclick={() => { v1 = [3,4]; }}>s2</button>
<button onclick={() => { v1 = [3]; }}>s3</button>

<output>
	<svelte:boundary>
		<div class="list">
			{#each v1 as k0 (k0)}
				<p id="e1-{k0}" transition:v0 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')} animate:a1>1</p>
			{/each}
		</div>
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
